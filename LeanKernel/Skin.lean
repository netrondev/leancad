import LeanKernel.Step

/-!
# Offsets and shells

In this file we build solids offset outward, offset inward and shelled, from the boundary of a solid. Every point
within `t` of the boundary has a nearest boundary point, which lies inside a face, on an edge or at a vertex. So the
region near a face is the face offset along its normals, and the region near an edge is the part of the tube around it
between the normals of its two faces. The region near a vertex is the part of the ball there that faces away from its
edges.

## Main definitions

* `slab`: the region a part of a face sweeps when offset along its normals.
* `near`: the region within `t` of some faces of a solid, as pieces to add or to subtract.
* `grown`, `shrunk`: a solid offset outward and inward.
* `hollowed`, `wrapped`: a solid shelled inside and outside.
* `Sheet.thickened`: a sheet thickened into a solid.

## Tags

offset, shell, thicken, face, edge, vertex, tube, ball
-/

namespace LeanKernel.Solid
open LeanKernel

/-- `onAxis c a s` is the solid `s`, built about the z axis, moved to the axis through `c` along `a`. Heights become
true distances from `c`. -/
def onAxis (c a : P3) (s : Solid) : Res Solid := do
  let k := a.smul (← rootOf "an axis" (a.dot a)).inv
  let i := Step.across k
  let i := i.smul (← rootOf "a way square to an axis" (i.dot i)).inv
  s.placed c i (k.cross i) k

/-- The position of the point `p` relative to the axis through `c` along `a`, given as `(ρ, h)`. Here `ρ` is its
distance out from the axis and `h` its height along it. -/
def sectionAt (c a p : P3) : Res P2 := do
  let len ← rootOf "an axis" (a.dot a)
  let h := a.dot (p - c) / len
  let w := p - c - a.smul (h / len)
  return (← rootOf "how far a point is from an axis" (w.dot w), h)

/-- `runs e n` is `true` when the curve of the edge of `e` runs counter-clockwise, viewed against `n`. -/
def runs (e : Coedge) (n : P3) : Bool :=
  match e.edge.curve.frame? with
  | some (_, u, w) => decide (((u.cross w).dot n).sign > 0)
  | none => false

def dot2' (a b : P2) : Surd := a.1 * b.1 + a.2 * b.2

/-- `flatLoop n l ends reach` is the solid over the planar loop `l`, built from convex parts and the segments of its
arcs, added or subtracted. Here `n` is the plane's normal, about which the loop runs counter-clockwise, and `ends` are
the planes the solid lies between. -/
def flatLoop (n : P3) (l : List Coedge) (ends : List (Surf × Bool)) (reach : P3) : Res Solid := do
  let box := fun (b : Box) => some (b.join (b.ivs |> fun v => ⟨((v.x + Iv.ofSurd reach.x).lo, (v.y + Iv.ofSurd reach.y).lo, (v.z + Iv.ofSurd reach.z).lo),
    ((v.x + Iv.ofSurd reach.x).hi, (v.y + Iv.ofSurd reach.y).hi, (v.z + Iv.ofSurd reach.z).hi)⟩))
  match l with
  | [⟨⟨.circle c _ _ _ r2, none, _, _⟩, _⟩] =>
    return prim ((.cyl c n r2, false) :: ends) (some (tubeBox c (c + reach) n (← rootOf "a circle's radius" r2)))
  | _ =>
    let points ← l.mapM fun e => match e.ends with
      | some (p, _) => .ok p
      | none => throw "a whole curve among others"
    -- We project along the coordinate axis closest to the normal, keeping the orientation.
    let big := fun (x y : Surd) => (x * x - y * y).sign ≥ 0
    -- Points are lifted back onto the plane `n · x = level`.
    let level := ((points.head?).map n.dot).getD 0
    let (flat, back) : (P3 → P2) × (P2 → P3) :=
      if big n.z n.x && big n.z n.y then
        let up := fun (x y : Surd) => vec x y ((level - n.x * x - n.y * y) / n.z)
        if n.z.sign > 0 then (fun p => (p.x, p.y), fun q => up q.1 q.2) else (fun p => (p.y, p.x), fun q => up q.2 q.1)
      else if big n.x n.y then
        let up := fun (y z : Surd) => vec ((level - n.y * y - n.z * z) / n.x) y z
        if n.x.sign > 0 then (fun p => (p.y, p.z), fun q => up q.1 q.2) else (fun p => (p.z, p.y), fun q => up q.2 q.1)
      else
        let up := fun (z x : Surd) => vec x ((level - n.x * x - n.z * z) / n.y) z
        if n.y.sign > 0 then (fun p => (p.z, p.x), fun q => up q.1 q.2) else (fun p => (p.x, p.z), fun q => up q.2 q.1)
    -- Each arc goes through its centre where the outline then still does not self-intersect, so that the planes run
    -- through the arc's axis. Where the outline would self-intersect, the arc goes by its chord.
    let hubs := l.map fun e => match e.edge.curve with | .circle c .. => some c | _ => none
    -- Consecutive arcs about one centre pass through it only once.
    let before := hubs.drop (hubs.length - 1) ++ hubs
    let hubbed := ((points.zip (hubs.zip before)).flatMap fun (p, c, b) =>
      if c.isSome && b == c && hubs.length > 1 then [] else p :: c.toList)
    let sound := fun (l : List P2) =>
      let walls := sides l
      l.Nodup && ccw l == l && (Brep.pairs walls).all fun ((a, b), (c, d)) =>
        -- Two sides that share an end must not fold back along each other, and other sides must not intersect.
        if b == c || d == a then
          let (x, y, z) := if b == c then (a, b, d) else (c, d, b)
          left x y z ≠ 0 || (dot2' (x.1 - y.1, x.2 - y.2) (z.1 - y.1, z.2 - y.2)).sign < 0
        else left a b c * left a b d > 0 || left c d a * left c d b > 0 ||
          (left a b c = 0 && left a b d = 0 &&
            [(c, a, b), (d, a, b), (a, c, d)].all fun (x, y, z) => (dot2' (x.1 - y.1, x.2 - y.2) (x.1 - z.1, x.2 - z.2)).sign > 0)
    let viaHubs := hubs.any (·.isSome) && points.length ≥ 2 && sound (hubbed.map flat)
    let points := if viaHubs then hubbed else points
    let corners := points.map flat
    let corners := if (sides corners).all fun (a, b) => corners.all fun c => left a b c = 0 then [] else corners
    let parts := convexParts corners.length corners (if viaHubs then hubs.filterMap fun c => c.map flat else [])
    if corners.length ≥ 3 && parts.isEmpty then throw "an outline that is in no convex parts"
    let wall := fun (a b : P3) => let m := (b - a).cross n; (Surf.plane m (m.dot a), false)
    let flats := parts.map fun part =>
      let part := part.map back
      prim ((sides part).map (fun (a, b) => wall a b) ++ ends) ((joinBoxes (part.map Box.point)).bind box)
    let arcs ← l.filterMapM fun e => do
      match e.edge.curve, e.ends with
      | .line .., _ => return none
      | .circle c _ _ _ r2, some (a, b) =>
        let turn := runs e n
        let left := decide (e.fwd = turn)      -- This holds when the arc runs counter-clockwise, viewed against `n`.
        let r ← rootOf "an arc's radius" r2
        let near := tubeBox c (c + reach) n r
        if viaHubs then
          -- This is the sector from one end to the other, of less than half a revolution.
          let (a, b) := if left then (a, b) else (b, a)
          if (((a - c).cross (b - c)).dot n).isZero then
            return some (left, prim ((.cyl c n r2, false) :: wall b a :: ends) (some near))
          if Surd.sign (((a - c).cross (b - c)).dot n) > 0 then
            return some (left, prim ((.cyl c n r2, false) :: wall c a :: wall b c :: ends) (some near))
          else return some (left, prim ((.cyl c n r2, false) :: ends) (some near) \ prim [wall c b, wall a c] none)
        return some (left, prim ((.cyl c n r2, false) :: (if left then wall b a else wall a b) :: ends) (some near))
      | _, _ => throw "a flat face with an edge that is no line or circle"
    let added := (arcs.filter (·.1)).map (·.2)
    let cut := (arcs.filter (!·.1)).map (·.2)
    match flats ++ added with
    | [] => throw "an outline of nothing"
    | all => return cuts (unions all) cut

/-- The solid of every point, revolved about the z axis, that is left of some of the `lines` of its cross-section and
within `more`. -/
def between (lines : List (P2 × P2)) (more : List (Surf × Bool)) (points : List P2) (r : Surd) : Solid :=
  let box := joinBoxes (points.map fun p =>
    let out := p.1 + r
    (Box.point (vec out out (p.2 + r))).join (Box.point (vec (-out) (-out) (p.2 - r))))
  prim (more ++ lines.filterMap fun (a, b) => turnedSide a b) box

/-- `turnedSlab s p q t` is the part of a face of revolution between the points `p` and `q` of its profile `s`, offset
by `t` along its normals and revolved about the z axis. Where `t` is negative, the offset is against the normals. Offset
inward past where its normals meet, only the part up to there has its nearest point on the face. -/
def turnedSlab (s : Surf) (p q : P2) (t : Surd) : Res Solid := do
  match s with
  | .cyl .. | .cone .. | .plane .. =>
    let d := (q.1 - p.1, q.2 - p.2)
    let len ← rootOf "a section's length" (d.1 * d.1 + d.2 * d.2)
    -- This is its normal pointing away from the axis, or against it upright.
    let m := (d.2 / len, -d.1 / len)
    let m := if m.1.sign < 0 then (-m.1, -m.2) else m
    let t := match s with
      | .cyl .. => if (p.1 + t).sign < 0 then -p.1 else t
      | _ => t
    let off := fun (x : P2) => (x.1 + m.1 * t, x.2 + m.2 * t)
    return revolve [p, q, off q, off p]
  | .torus _ _ R r =>
    -- We take a sector of the tube's cross-section, counter-clockwise from `p` to `q`, of at most half a revolution.
    let o := vec 0 0 0; let z := vec 0 0 1
    let (lo, hi) := if t.sign > 0 then (r, r + t) else (r + t, r)
    let round := (Surf.torus o z R hi, false) :: (if lo.sign > 0 && (R + lo).sign > 0 then [(Surf.torus o z R lo, true)] else [])
    return between [((R, 0), p), (q, (R, 0))] round [(R, 0)] hi
  | _ => throw "not a turned face's section"

/-- `wedge c a p q s` is the part of the solid `s` about the axis `a` through `c`, from the point `p` round to `q`,
viewed against `a`: nothing more than half a turn. -/
def wedge (c a p q : P3) (s : Solid) : Res Solid := do
  let m := a.cross (p - c)
  let n := a.cross (q - c)
  -- From `p` we keep `m · x ≥ 0`, and up to `q` we keep `n · x ≤ 0`.
  let small := (m.dot (q - c)).sign ≥ 0
  let sides := [(Surf.plane (-m) (-(m.dot c)), false), (Surf.plane n (n.dot c), false)]
  if small then return s ∩ prim sides none
  return s \ prim (sides.map fun (s, f) => (s, !f)) none

/-- `slab f loops t inward` is the region that a part of the face `f` sweeps when offset by `t` along its normals. It
goes out of the solid, or into it when `inward` holds. -/
def slab (f : Face) (loops : List (List Coedge)) (t : Surd) (inward : Bool) : Res Solid := do
  let along := f.out != inward          -- This holds when the offset is along the surface's own outward normal.
  let t' := if along then t else -t
  let all := loops.flatten
  match f.surf with
  | .plane n d =>
    let len ← rootOf "a plane's normal" (n.dot n)
    let n := n.smul len.inv
    let d := d / len
    let out := if f.out then n else -n
    let ends := if along then [(Surf.plane n (d + t), false), (Surf.plane (-n) (-d), false)]
      else [(Surf.plane n d, false), (Surf.plane (-n) (t - d), false)]
    let reach := n.smul t'
    -- The outer loop runs counter-clockwise about the outward normal.
    let sized ← loops.mapM fun l => do
      let v ← l.mapM Coedge.moment
      return (l, (Val.sum (v.map fun (m : V3 Val) => m.dot (V3.of out))).enclose.lo > 0 |> decide)
    match sized.filter (·.2), sized.filter (!·.2) with
    | [(o, _)], holes =>
      let o ← flatLoop out o ends reach
      let holes ← holes.mapM fun (l, _) => flatLoop (-out) l ends reach
      return cuts o holes
    | _, _ => throw "a flat face of more outlines than one"
  | .sphere c r2 =>
    let r ← rootOf "a ball's radius" r2
    let (lo, hi) := if along then (r, r + t) else (r - t, r)
    let shell := (Surf.sphere c (hi * hi), false) :: (if lo.sign > 0 then [(Surf.sphere c (lo * lo), true)] else [])
    let limits ← all.mapM fun e => do
      match e.edge.curve with
      | .circle o a _ _ rr =>
        -- This is the side of the edge that the face is on, bounded by a cone from the centre or a plane through it.
        let p := e.edge.curve.point ((e.edge.ends.map (·.1)).getD (.turn 1 0))
        let g := p - c
        let way := e.edge.curve.way ((e.edge.ends.map (·.1)).getD (.turn 1 0))
        let into := (if f.out then g else -g).cross (if e.fwd then way else -way)
        let w := o - c
        if w.isZero then return (Surf.plane (if (a.dot into).sign > 0 then -a else a) (if (a.dot into).sign > 0 then -(a.dot c) else a.dot c), false)
        return (Surf.cone c w (rr / w.dot w), (w.dot into).sign < 0)
      | _ => throw "a ball's face with an edge that is no circle"
    return prim (shell ++ limits) (some ((Box.point c).grow (up hi)))
  | .torus c a R r =>
    if all.isEmpty then
      let (lo, hi) := if along then (r, r + t) else (r - t, r)
      let whole := fun (r : Surd) => prim [(.torus c a R r, false)] (some ((Box.point c).grow (up (R + r))))
      -- Nothing is left inside where the tube is gone, or a lemon's disc no longer crosses the axis.
      return if lo.sign > 0 && (R + lo).sign > 0 then whole hi \ whole lo else whole hi
    turned c a t' along all
  | .cyl c a _ | .cone c a _ => turned c a t' along all
  | .quad .. | .husk .. =>
    if !all.isEmpty then throw s!"a part of a {f.surf.kind}'s face moved along its normals is not done"
    let some moved ← Solid.Surf.out f.surf t' | throw "a face moved in to nothing"
    let (lo, hi) := if along then (f.surf, moved) else (moved, f.surf)
    let box ← match hi with
      | .husk c u _ w long s => pure (Surf.huskBox c u w long s)
      | .sphere c r2 => pure ((Box.point c).grow (Iv.sqrtOfSquare (.ofSurd r2)).hi)
      | s => do
        let some (c, u, _, w, long) ← Surf.spheroid? s | throw "a surface without end"
        pure (Surf.huskBox c u w long 0)
    return prim [(hi, false), (lo, true)] (some box)
  | _ => throw s!"a {f.surf.kind}'s face moved along its normals is none of these surfaces"
where
  /-- A face of revolution bounded by circles about its axis, either full or between two of its sections. -/
  turned (c a : P3) (t' : Surd) (along : Bool) (all : List Coedge) : Res Solid := do
    let round := all.filter fun e => match e.edge.curve with
      | .circle o b .. => a.parallel b && a.parallel (o - c)
      | _ => false
    let rest := all.filter fun e => !round.any (·.is e)
    let at_ ← round.mapM fun e => sectionAt c a (e.edge.curve.point ((e.edge.ends.map (·.1)).getD (.turn 1 0)))
    let at_ := at_.foldl (fun acc p => if acc.contains p then acc else acc ++ [p]) ([] : List P2)
    let whole ← match f.surf, at_ with
      | .torus _ _ R r, [p, q] =>
        -- We go around the tube's cross-section in the face's direction, from the circle it follows to the other.
        let some e := round.find? fun e => (sectionAt c a (e.edge.curve.point ((e.edge.ends.map (·.1)).getD (.turn 1 0)))).toOption == some p | throw "no circle"
        let turn := runs e a
        let first := decide (e.fwd = f.out) = turn
        let (p, q) := if first then (p, q) else (q, p)
        -- We go at most a quarter turn at a time.
        let turns := fun (x : P2) => (((x.1 - R) / r, x.2 / r) : Surd × Surd)
        let stop := turnFrom (turns p) (turns q)
        let quarters : List (Surd × Surd) := [(1, 0), (0, 1), (-1, 0), (0, -1)]
        let mids := sortBy (fun x y => turnLt (turnFrom (turns p) x) (turnFrom (turns p) y))
          (quarters.filter fun x => let y := turnFrom (turns p) x; !(y.2.isZero && y.1.sign > 0) && turnLt y stop)
        let l := p :: mids.map (fun x => (R + r * x.1, r * x.2)) ++ [q]
        pure (unions (← (l.zip (l.drop 1)).mapM fun (p, q) => turnedSlab f.surf p q t'))
      | .cone tip _ _, [p] =>
        -- The face closes at its apex. That is a vertex too, where the offset face opens up.
        let o ← sectionAt c a tip
        let s ← turnedSlab f.surf o p t'
        if !along then pure s else
          let d := (p.1 - o.1, p.2 - o.2)
          let len ← rootOf "a section's length" (d.1 * d.1 + d.2 * d.2)
          let m := (d.2.abs / len * t', -(d.1 / len * t') * Surd.ofRat d.2.sign)
          let e := (o.1 + m.1, o.2 + m.2)
          let cap := between [if d.2.sign > 0 then (e, o) else (o, e)] [(.sphere (vec 0 0 o.2) (t' * t'), false)] [o] t' 
          pure (s ∪ cap)
      | _, [p, q] => turnedSlab f.surf p q t'
      | _, _ => throw s!"a {f.surf.kind}'s face between no two circles about its axis"
    limit (← whole.onAxis c a) rest all
  /-- The solid `s` restricted to between two sections, where the face does not go all the way round. -/
  limit (s : Solid) (rest all : List Coedge) : Res Solid := do
    if rest.isEmpty then return s
    let (c, a) := match f.surf with | .cyl c a _ | .cone c a _ | .torus c a _ _ => (c, a) | _ => (vec 0 0 0, vec 0 0 1)
    -- The circular edges run from one section to the other, counter-clockwise about `a`.
    let some e := all.find? (fun e => match e.edge.curve, e.edge.ends with
      | .circle o b .., some _ => a.parallel b && a.parallel (o - c)
      | _, _ => false) | throw "a turned face between no arcs"
    if rest.length ≠ 2 then throw "a turned face of more than four edges"
    let some (p, q) := e.edge.ends.map fun (x, y) => (e.edge.curve.point x, e.edge.curve.point y) | throw "no arc"
    let turn := runs e a
    if turn then wedge c a p q s else wedge c a q p s

/-- One of the faces of the edge `e`, at the point `p` of the edge. It is given with the solid's outward normal and the
direction into the face, both unit vectors. -/
def beside (b : Brep) (e : Edge) (p way : P3) (u : Use) : Res (Surf × P3 × P3) := do
  let some s := b.surfs[u.surf]? | throw "no such surface"
  let g := s.grad p
  let n := if u.out then g else -g
  let n := n.smul (← rootOf "a normal's length" (n.dot n)).inv
  let _ := e
  let w := n.cross (if u.fwd then way else -way)
  return (s, n, w.smul (← rootOf "an edge's length" (w.dot w)).inv)

/-- `near b t inward kept sharp` is the region within `t` of the faces that `kept` accepts, outside the solid or inside
it, as pieces to add or to subtract. When `sharp` holds, the offset faces are extended past an edge until they meet. -/
def near (b : Brep) (t : Surd) (inward : Bool) (kept : Surf → Bool) (sharp : Bool := false) : Res (List Solid) := do
  let faces := (← b.faces).filter fun f => kept f.surf
  let slabs := (← faces.mapM fun f => do
    let groups ← if f.loops.isEmpty then pure [[]] else Step.partsOf f
    groups.mapM fun l => slab f l t inward).flatten
  let met ← b.edges.mapM fun e => do
    let at_ := (e.ends.map (·.1)).getD (match e.curve with | .line .. => .t 0 | _ => .turn 1 0)
    let p := e.curve.point at_
    let way := e.curve.way at_
    let by_ ← e.uses.mapM fun u => do
      let (s, n, i) ← beside b e p way u
      -- This is the inside of the offset surface. Nothing bounds it where the face has shrunk away.
      let along := u.out != inward
      let moved ← if sharp && kept s then Surf.out s (if along then t else -t) else pure none
      return (kept s, if inward then -n else n, i, (moved.map (·, !along)).toList)
    match by_ with
    | [] => return (e, false, [])
    -- This is where a sheet ends.
    | [_] => return (e, true, [])
    | [(k, m, i, o), (k', m', i', o')] =>
      if !k && !k' then return (e, false, [])
      if k && k' then
        let s := (m'.dot i).sign
        if s = 0 && (m.dot m').sign < 0 then throw "a knife's edge"
        return (e, true, if s < 0 then [(m, i, o), (m', i', o')] else [])
      let (m, i, i') := if k then (m, i, i') else (m', i', i)
      -- Only one face is kept. None of it is in the solid unless the two faces open wide.
      return (e, true, if (i.dot i').sign ≥ 0 then [] else [(m, i, o ++ o')])
    | _ => throw "an edge of more faces than two"
  let size := joinBoxes (b.edges.filterMap fun e => match e.ends with
    | some (x, y) => some ((Box.point (e.curve.point x)).join (Box.point (e.curve.point y)))
    | none => e.curve.box?)
  let reach := match size with
    | some b => Surd.ofRat ((b.hi.1 - b.lo.1) + (b.hi.2.1 - b.lo.2.1) + (b.hi.2.2 - b.lo.2.2)).ceil
    | none => 0
  -- No box bounds the extended part, since the offset faces themselves bound it.
  let bounded := fun (ball : Surf × Bool) (moved sides : List (Surf × Bool)) (box : Option Box) =>
    if sharp then prim (moved ++ sides) none else prim (ball :: sides) box
  let tubes ← met.filterMapM fun (e, _, l) => do
    if l.isEmpty then return none
    let moved := l.flatMap (·.2.2)
    match e.curve, e.ends with
    | .line p v, some (x, y) =>
      let p' := e.curve.point x; let q' := e.curve.point y
      let _ := p
      if let [(m, i, _)] := l then
        -- Only one face is kept. We take the face itself, extended and offset.
        return some (prim [(.plane v (v.dot q'), false), (.plane (-v) (-(v.dot p')), false), (.plane i (i.dot p'), false),
          (.plane m (m.dot p' + t), false), (.plane (-m) (-(m.dot p')), false)]
          ((joinBoxes [Box.point p', Box.point q']).map (·.grow (up (t + reach)))))
      return some (bounded (.cyl p' v (t * t), false) moved ([(.plane v (v.dot q'), false), (.plane (-v) (-(v.dot p')), false)] ++
        l.map fun (_, i, _) => (.plane i (i.dot p'), false)) (some (tubeBox p' q' v t)))
    | .circle c a u w r2, ends =>
      let p := e.curve.point ((ends.map (·.1)).getD (.turn 1 0))
      let (rho, h) ← sectionAt c a p
      let len ← rootOf "an axis" (a.dot a)
      let flat := fun (m : P3) => ((m.dot (p - c) / rho, m.dot a / len) : P2)
      let _ := r2
      let off := fun (x : P2) (t : Surd) => ((rho + x.1 * t, h + x.2 * t) : P2)
      let s ← match l with
        | [(m, _, _), (m', _, _)] =>
          let (x, y) := (flat m, flat m')
          let turn := (x.1 * y.2 - x.2 * y.1).sign > 0
          let (x, y) := if turn then (x, y) else (y, x)
          let lines := [((rho, h), off x t), (off y t, (rho, h))]
          if sharp then
            let prim sides _ ← (between lines [] [] 0).onAxis c a | throw "an arc's wedge"
            pure (prim (moved ++ sides) none)
          else (between lines [(.torus (vec 0 0 h) (vec 0 0 1) rho t, false)] [(rho, h)] t).onAxis c a
        | [(m, i, _)] =>
          -- Only one face is kept. We take the face itself, extended and offset.
          let (x, y) := (flat m, flat (-i))
          let far := fun (p : P2) => ((p.1 + y.1 * reach, p.2 + y.2 * reach) : P2)
          (revolve [(rho, h), off x t, far (off x t), far (rho, h)]).onAxis c a
        | _ => throw "an arc's tube by no face"
      match ends with
      | none => return some s
      | some (x, y) =>
        let a := u.cross w
        return some (← wedge c a (e.curve.point x) (e.curve.point y) s)
    | _, _ => throw "the tube about an edge that is no line or circle"
  -- At each vertex we take the part of the ball that faces away from all its edges.
  let points := (b.edges.filterMap fun e => e.ends.map fun (x, y) => [e.curve.point x, e.curve.point y]).flatten
    |>.foldl (fun acc p => if acc.contains p then acc else p :: acc) ([] : List P3)
  let balls ← points.filterMapM fun p => do
    let at_ := met.flatMap fun (e, k, l) => match e.ends with
      | some (x, y) =>
        if !k then [] else
        (if e.curve.point x == p then [(e.curve.way x, l.flatMap (·.2.2), l.isEmpty)] else []) ++
        (if e.curve.point y == p then [(-(e.curve.way y), l.flatMap (·.2.2), l.isEmpty)] else [])
      | none => []
    -- A vertex with fewer than two open edges contributes nothing of its own.
    if (at_.filter (!·.2.2)).length < 2 then return none
    let ds := at_.map (·.1)
    let rays := (Brep.pairs ds).flatMap fun (x, y) => let r := x.cross y; [r, -r]
    let rays := rays.filter fun r => !r.isZero && ds.all fun d => (d.dot r).sign ≤ 0
    let wide := (Brep.pairs rays).any fun (x, y) => let n := x.cross y; rays.any fun z => !(n.dot z).isZero
    if !wide then return none
    let limits := ds.foldl (fun acc d => if acc.any fun (x : P3) => x.parallel d && (x.dot d).sign > 0 then acc else d :: acc) ([] : List P3)
    return some (bounded (.sphere p (t * t), false) (at_.flatMap (·.2.1)) (limits.map fun d => (.plane d (d.dot p), false)) (some ((Box.point p).grow (up t))))
  return slabs ++ tubes ++ balls

/-- `grownRod sides t` is the set of points within `t` of a circular or elliptic cylinder between two planar ends at any
angle. It is `none` if `sides` is not such a cylinder. Points by the wall lie inside the offset wall, up to the planes
through its points nearest to the edges of the ends. Points by an end, past such a plane, are within `t` of the end
itself. -/
def grownRod (sides : List (Surf × Bool)) (t : Surd) : Res (Option Solid) := do
  let flats := sides.filterMap fun | (.plane n d, flip) => some (if flip then (-n, -d) else (n, d)) | _ => none
  let walls := sides.filter fun (s, _) => !(s matches .plane ..)
  let ([(wall, false)], [_, _]) := (walls, flats) | return none
  let along ← match wall with
    | .cyl _ a _ => pure a
    | .tube _ u w => pure (u.cross w)
    | _ => return none
  let b ← Brep.make (prim sides none)
  if b.edges.length ≠ 2 || b.edges.any (·.ends.isSome) then return none
  let some moved ← Solid.Surf.out wall t | return none
  let side := fun (n p : P3) => (Surf.plane n (n.dot p), false)
  let ends ← flats.mapM fun (n, d) => do
    let some e := b.edges.find? fun e => ((e.curve.meets (.plane n d)).toOption.any (·.isNone)) | throw "an end with no edge"
    let some (c, u, w) := e.curve.frame? | throw "an end with no round edge"
    if let .circle _ a _ _ r2 := e.curve then
      let r ← rootOf "a cylinder's radius" r2
      let len ← rootOf "a plane's normal" (n.dot n)
      let round := prim [(.torus c a r t, false), side (-n) c] (some ((Box.point c).grow (up (r + t))))
      let flat := prim [(.cyl c a r2, false), side (-n) c, (.plane n (d + t * len), false)] (some ((Box.point c).grow (up (r + t))))
      return ((n, c), [round, flat])
    let (u, w) ← squared u w
    let s := t / (← rootOf "an ellipse's half axis" (u.dot u))
    -- For an end perpendicular to an elliptic wall, the plane is the end's own.
    let m ← if n.parallel along then pure n else do
      let some (_, x, y) := (← Curve.plateRims u w s).find? fun (a, _) => a.parallel along | throw "an elliptic cylinder cut aslant and grown is not done"
      let m := x.cross y
      pure (if (m.dot n).sign < 0 then -m else m)
    return ((m, c), [prim [(.plate c u w s, false), side (-m) c] (some (Surf.huskBox c u w false s))])
  return some (unions (prim ((moved, false) :: ends.map fun ((m, c), _) => side m c) none :: ends.flatMap (·.2)))

/-- The set of points within `t` of the solid `s`. -/
def grown (s : Solid) (t : Surd) : Res Solid := do
  if let prim sides _ := s then
    if let some x ← grownRod sides t then return x
  return unions (s :: (← near (← Brep.make s) t false fun _ => true))

/-- The set of points of the solid `s` at least `t` from its outside. -/
def shrunk (s : Solid) (t : Surd) : Res Solid := do
  -- We shrink an intersection of several half-spaces by shrinking each. For a plane, sphere,
  -- cylinder or cone, that is the same kind of surface offset inward.
  let rec each : Solid → Res (Option Solid)
    | prim sides box => do
      let l ← sides.mapM fun (s, flip) => do
        match s with
        | .plane n d => return (← Solid.Surf.out (if flip then .plane (-n) (-d) else s) (-t)).map (·, false)
        | .sphere .. | .cyl .. | .quad .. | .husk .. | .tube .. => return (← Solid.Surf.out s (if flip then t else -t)).map (·, flip)
        | .cone .. => if flip then return none else return (← Solid.Surf.out s (-t)).map (·, false)
        | _ => return none
      return if l.all (·.isSome) then some (prim (l.filterMap id) box) else none
    | inter a b => do
      match ← each a, ← each b with
      | some a, some b => return some (a ∩ b)
      | _, _ => return none
    | _ => return none
  if let some x ← each s then return x
  return cuts s (← near (← Brep.make s) t true fun _ => true)

/-- The set of points of the solid `s` within `t` of its faces, except faces on the surfaces that `opening`
accepts. -/
def hollowed (s : Solid) (t : Surd) (opening : Surf → Bool) : Res Solid := do
  return s ∩ unions (← near (← Brep.make s) t true fun f => !opening f)

/-- The set of points outside the solid `s` within `t` of its faces, except faces on the surfaces that `opening`
accepts. -/
def wrapped (s : Solid) (t : Surd) (opening : Surf → Bool) : Res Solid := do
  return unions (← near (← Brep.make s) t false fun f => !opening f)

/-- A sheet is the part of one recipe's boundary that lies inside another, made of faces with no solid behind them.
Its outward side is the recipe's. -/
structure Sheet where
  of : Solid
  within : Solid := prim [] none

/-- `s.thickened out in_ sharp` is the set of points whose nearest point is within the sheet and that are no further
from it than `out` on one side and `in_` on the other. Each face is offset along its normals, with a fillet over its
creases. When `sharp` holds, the offset faces are instead extended until they meet. -/
def Sheet.thickened (s : Sheet) (out in_ : Surd) (sharp : Bool := false) : Res Solid := do
  let b ← Brep.make (s.of ∩ s.within)
  let ends := (s.within.number none []).1.map (·.1)
  let kept := fun f => !ends.any fun e => (e.same f).isSome
  let edges := b.edges.map fun e => { e with uses := e.uses.filter fun u => (b.surfs[u.surf]?).any kept }
  let side := fun (t : Surd) (inward : Bool) => if t.isZero then pure [] else near { b with edges := edges } t inward kept sharp
  -- What reaches through the sheet to its other side does not belong to this side.
  let o ← side out false
  let i ← side in_ true
  return unions ((if o.isEmpty then [] else [unions o \ s.of]) ++ if i.isEmpty then [] else [unions i ∩ s.of])

end LeanKernel.Solid
