import LeanKernel.Skin

/-!
# Edits

In this file we define edge chamfers and fillets, drafted sides, and deleted and moved faces.

## Main definitions

* `Solid.bevelled`, `Solid.bevelledTo`: chamfers of edges.
* `Solid.blended`: edges shaped to a conic tangent to their faces.
* `Solid.filleted`, `Solid.eased`: fillets of constant radius and of linearly varying radius.
* `Solid.opened`, `Solid.filled`: every convex edge filleted, or every concave edge filled.
* `Solid.edited`: faces deleted or moved.
* `Solid.drafted`: sides drafted.

## Tags

chamfer, fillet, blend, conic, draft, face deletion, edge, cross-section
-/

namespace LeanKernel.Solid
open LeanKernel

/-!
### Edges, by their cross-section

In the plane perpendicular to an edge, its two faces are lines or circles that intersect at one point. A chamfer is a
chord between them, and a fillet is an arc tangent to both.
-/

/-- A `Side` is a face's cross-section at an edge, either straight or an arc about a centre. The field `into` is the
unit direction away from the edge. -/
structure Side where
  into : P2
  out : P2
  centre : Option P2

def dot2 (a b : P2) : Surd := a.1 * b.1 + a.2 * b.2
def add2 (a b : P2) (t : Surd) : P2 := (a.1 + b.1 * t, a.2 + b.2 * t)

/-- `s.chord p d` is the point on the side `s` at straight-line distance `d` from the edge at `p`. -/
def Side.chord (s : Side) (p : P2) (d : Surd) : Res P2 := do
  match s.centre with
  | none => return add2 p s.into d
  | some c =>
    let w := (p.1 - c.1, p.2 - c.2)
    let r2 := dot2 w w
    let co := 1 - d * d / (2 * r2)
    let si ← rootOf "a chord's turn" (1 - co * co)
    let r ← rootOf "an arc's radius" r2
    return (c.1 + w.1 * co + s.into.1 * r * si, c.2 + w.2 * co + s.into.2 * r * si)

/-- A `Bevel` specifies where a chamfer goes. It is either `d` along the first face and `e` along the second, or `d`
along the first face at an angle to it, given by its cosine and sine. -/
inductive Bevel where
  | two (d e : Surd)
  | angle (d cos sin : Surd)

/-- `b.ends p s t` is the pair of ends of the cross-section of the chamfer `b`. -/
def Bevel.ends (b : Bevel) (p : P2) (s t : Side) : Res (P2 × P2) := do
  match b with
  | .two d e => return (← s.chord p d, ← t.chord p e)
  | .angle d cos sin =>
    let a ← s.chord p d
    if s.centre.isSome then throw "a bevel's angle from a round face"
    -- The direction `u` points back toward the edge, rotated toward the other face.
    let side := if (s.into.1 * t.into.2 - s.into.2 * t.into.1).sign < 0 then -1 else (1 : Surd)
    let back := (-s.into.1, -s.into.2)
    let sin := -(sin * side)
    let u := (back.1 * cos - back.2 * sin, back.1 * sin + back.2 * cos)
    match t.centre with
    | none =>
      let n := t.out
      let k := dot2 u n
      if k.isZero then throw "a bevel along its face"
      return (a, add2 a u (dot2 (p.1 - a.1, p.2 - a.2) n / k))
    | some c =>
      let w := (a.1 - c.1, a.2 - c.2)
      let v := (p.1 - c.1, p.2 - c.2)
      let l ← Curve.roots (dot2 u u) (2 * dot2 w u) (dot2 w w - dot2 v v)
      match l.filter (·.sign > 0) with
      | x :: rest => return (a, add2 a u (rest.foldl (fun x y => if (y - x).sign < 0 then y else x) x))
      | [] => throw "a bevel that misses its face"

/-- `touching p s t r convex` is the disc of radius `r` tangent to both sides near the edge, given by its centre and
its two points of tangency. The disc is inside the solid where the edge is convex, and outside it otherwise. Each side
runs through the edge `p`, or through `ps` and `pt`, where the disc has rolled on past the edge's faces. Of two
centres, it keeps those whose disc touches each side at or past where the side starts, and refuses where neither does.
Where a side is a turn the disc rides, a circle of no radius about where the side starts, the disc keeps off the face
beyond the turn. -/
def touching (p : P2) (s t : Side) (r : Surd) (convex : Bool) (ps : P2 := p) (pt : P2 := p) : Res (P2 × P2 × P2) := do
  let k := if convex then -r else r
  -- We offset each side by `k` along its outward normal, which gives a line `n · x = d` or a circle.
  let moved := fun (s : Side) (p : P2) => do
    match s.centre with
    | none => return (none, s.out, dot2 s.out p + k)
    | some c =>
      let w := (p.1 - c.1, p.2 - c.2)
      let rr ← rootOf "an arc's radius" (dot2 w w)
      let rr := if (dot2 w s.out).sign > 0 then rr + k else rr - k
      return ((some c, (0, 0), rr) : Option P2 × P2 × Surd)
  let x ← moved s ps
  let y ← moved t pt
  let onCircle := fun (n : P2) (d : Surd) (c : P2) (rr : Surd) => do
    -- These are the intersections of a line and a circle. The normal `n` may have any length.
    let n2 := dot2 n n
    let off := d - dot2 n c
    let h ← rootOf "a round's centre" ((rr * rr - off * off / n2) / n2)
    let m := add2 c n (off / n2)
    return ([add2 m (-n.2, n.1) h, add2 m (n.2, -n.1) h] : List P2)
  let places ← match x, y with
    | (none, n, d), (none, m, e) =>
      let det := n.1 * m.2 - n.2 * m.1
      if det.isZero then throw "a round between two faces that run on into each other"
      pure [((d * m.2 - n.2 * e) / det, (n.1 * e - d * m.1) / det)]
    | (none, n, d), (some c, _, rr) | (some c, _, rr), (none, n, d) => onCircle n d c rr
    | (some c, _, rr), (some c', _, rr') =>
      let n := (2 * (c'.1 - c.1), 2 * (c'.2 - c.2))
      onCircle n (dot2 c' c' - dot2 c c + rr * rr - rr' * rr') c rr
  -- Where the disc rides a turn there are two centres, mirror images of each other, and the nearer to the edge may be
  -- the one whose disc touches the other side behind where that side starts, off its face, or reaches over the face
  -- beyond the turn. One place is left to `Corner.rolled`, which tells which side then rides its turn.
  let onward := fun (o : P2) (s : Side) (q : P2) => match s.centre with
    | none => let x := add2 o s.out (-k); decide ((dot2 (x.1 - q.1, x.2 - q.2) s.into).sign ≥ 0)
    | some c => if q == c then decide ((dot2 (o.1 - q.1, o.2 - q.2) s.into).sign ≤ 0)
      else decide ((dot2 (o.1 - c.1, o.2 - c.2) s.into).sign ≥ 0)
  let places ← match places with
    | [o] => pure [o]
    | _ =>
      let kept := places.filter fun o => onward o s ps && onward o t pt
      if kept.isEmpty then throw s!"a round of {r} that touches a face's surface only off the face"
      pure kept
  let far := fun (q : P2) => dot2 (q.1 - p.1, q.2 - p.2) (q.1 - p.1, q.2 - p.2)
  -- Where there is a choice, the centre is ahead of the edge.
  let way := (s.into.1 + t.into.1, s.into.2 + t.into.2)
  let ahead := places.filter fun q => (dot2 (q.1 - p.1, q.2 - p.2) way).sign > 0
  let o := match if convex && !ahead.isEmpty then ahead else places with
    | x :: rest => rest.foldl (fun x y => if (far y - far x).sign < 0 then y else x) x
    | [] => p
  let touch := fun (s : Side) (p : P2) => do
    match s.centre with
    | none => return add2 o s.out (-k)
    | some c =>
      let w := (o.1 - c.1, o.2 - c.2)
      let len ← rootOf "a round's touch" (dot2 w w)
      let v := (p.1 - c.1, p.2 - c.2)
      return (add2 c w ((← rootOf "an arc's radius" (dot2 v v)) / len) : P2)
  return (o, ← touch s ps, ← touch t pt)

/-- `bendsIn p s t` is whether the material lies between the sides `s` and `t`, which leave the edge in the same
direction. -/
def bendsIn (p : P2) (s t : Side) : Bool :=
  let bend := fun (s : Side) => match s.centre with
    | none => ((0, 0) : P2)
    | some c => let w := (c.1 - p.1, c.2 - p.2); let k := (dot2 w w).inv; (w.1 * k, w.2 * k)
  let x := bend s; let y := bend t
  (dot2 s.out (y.1 - x.1, y.2 - x.2)).sign < 0

/-- A `Stop` records where an edge ends. The edge ends perpendicular to itself where the next edge continues from it
or a face crosses it perpendicularly. Otherwise it ends at the faces that cross it, on the side it comes from. -/
structure Stop where
  at_ : P3
  /-- The direction continuing out of the edge. -/
  on : P3
  faces : List (Surf × Bool)
  /-- The faces that the edge ends at and only touches, on its side. Anything running along the edge goes no further
  than they do. -/
  beside : List (Surf × Bool)

/-- `stopAt b g p d e` is the `Stop` found where the edge `g`, or the curve it lies on, leaves `p` in direction `d`,
curving by `e`. -/
def stopAt (b : Brep) (g : Edge) (p d e : P3) : Stop :=
  -- An edge that only comes back the way it came, as beside a curved wall the edge touches, does not continue it.
  let goesOn := fun (w : P3) => d.parallel w && decide ((d.dot w).sign > 0)
  let runsOn := b.edges.any fun h => h.curve != g.curve && match h.ends with
    | some (x, y) => (h.curve.point x == p && goesOn (h.curve.way x)) || (h.curve.point y == p && goesOn (-(h.curve.way y)))
    | none => false
  -- Only the surfaces of the faces that meet at `p` end the edge there: others the solid was made from, such as a chord
  -- that a segment of its outline was cut by, have no face there.
  let ending := b.edges.flatMap fun h => match h.ends with
    | some (x, y) => if [x, y].any fun x => h.curve.point x == p then h.uses.map (·.surf) else []
    | none => []
  let met := if runsOn then [] else b.surfs.zipIdx.filterMap fun (s, i) =>
    if g.uses.any (·.surf = i) || !ending.contains i || s.side p ≠ 0 then none else
      some (s, i, s.sideJet (Surf.along p (-d) e), s.sideJet (Surf.along p d e))
  let faces := met.filterMap fun (s, _, here, there) =>
    if here = there then none else some (s, (if here = 0 then decide (there < 0) else decide (here > 0)))
  let beside := met.filterMap fun (s, _, here, there) =>
    if here = there && here ≠ 0 then some (s, decide (here > 0)) else none
  let square := faces.all fun (s, _) => match s with | .plane n _ => n.parallel d | _ => false
  ⟨p, d, if square then [] else faces, beside⟩

/-- A `Corner` is an edge together with the parts of its cross-section. -/
structure Corner where
  at_ : P2
  first : Side
  second : Side
  convex : Bool
  /-- How what is drawn on the cross-section is carried along the edge. It goes around this axis, or straight along
  the edge where there is none. -/
  axis : Option (P3 × P3)
  frame : P3 × P3 × P3
  /-- Where the edge starts and where it stops, if it does. -/
  ends : Option (Stop × Stop)
  /-- The semi-axes of an elliptic edge, the longer first. Its cross-section is at the end of the longer one. -/
  oval : Option (P3 × P3)
  /-- The faces of the first side and the second. -/
  uses : Use × Use
  /-- The cross-section of a face from its surface, outward normal and direction away from its edge, where that face
  lies along the edge as the edge's own faces do. -/
  side : Surf → P3 → P3 → Res Side

/-- `e.middle` is the parameter of the middle of the edge `e`, or of a point near it on an arc: the point that `pick`
is asked about. -/
def _root_.LeanKernel.Edge.middle (e : Edge) : Curve.At :=
  match e.curve, e.ends with
  | .line .., some (.t x, .t y) => .t ((x + y) * Surd.ofRat (1 / 2))
  | .line .., _ => .t 0
  | _, some (.turn x y, .turn x' y') => ((LeanKernel.between (x, y) (x', y')).map fun ((c, s) : Surd × Surd) => Curve.At.turn c s).getD (.turn x y)
  | _, some (x, _) => x
  | _, none => .turn 1 0

/-- `e.mark` is the point of the edge `e` that `pick` is asked about. -/
def _root_.LeanKernel.Edge.mark (e : Edge) : P3 := e.curve.point e.middle

/-- `corners' b pick first` is the list of cross-sections of the edges that `pick` selects. Each is determined by a
point on the edge and its two faces, and the face for which `first` holds is put first. -/
def corners' (b : Brep) (pick : P3 → Bool) (first : Surf → Bool) : Res (List Corner) := do
  let l ← b.edges.filterMapM fun e => do
    let at_ := e.middle
    let p := e.curve.point at_
    if !pick p then return none
    let by_ ← e.uses.mapM fun u => do return (u, ← beside b e p (e.curve.way at_) u)
    let [(us, s, n, i), (ut, t, m, j)] := by_ | throw "an edge of more faces than two"
    let ((us, s, n, i), (ut, t, m, j)) := if first t && !first s then ((ut, t, m, j), (us, s, n, i)) else ((us, s, n, i), (ut, t, m, j))
    let convex := decide ((m.dot i).sign < 0)
    let ends := e.ends.map fun (x, y) =>
      let stop := fun (x : Curve.At) (back : Bool) =>
        let q := e.curve.point x; let d := e.curve.way x
        let bend := match e.curve with | .circle c .. => (c - q).smul (Surd.ofRat (1 / 2)) | _ => vec 0 0 0
        stopAt b e q (if back then -d else d) bend
      (stop x true, stop y false)
    match e.curve with
    | .line _ v =>
      -- We take its cross-section in the perpendicular plane, with axes along the first face and its outward normal.
      let flat := fun (w : P3) => ((w.dot i, w.dot n) : P2)
      let side := fun (s : Surf) (n i : P3) => do
        let centre ← match s with
          | .plane .. => pure none
          | .cyl c a _ => if a.parallel v then pure (some (flat (c - p))) else throw "an edge along a tube aslant"
          | _ => throw s!"an edge of a {s.kind} along a line"
        return (⟨flat i, flat n, centre⟩ : Side)
      let (x', y') := (← side s n i, ← side t m j)
      let convex := if (m.dot i).isZero then bendsIn (0, 0) x' y' else convex
      return some ⟨(0, 0), x', y', convex, none, (p, i, n), ends, none, (us, ut), side⟩
    | .circle c a u v _ =>
      let len ← rootOf "an axis" (a.dot a)
      let k := a.smul len.inv
      let w := p - c
      let rho ← rootOf "a rim's radius" (w.dot w)
      let out := w.smul rho.inv
      let flat := fun (w : P3) => ((w.dot out, w.dot k) : P2)
      let side := fun (s : Surf) (n i : P3) => do
        let centre ← match s with
          | .sphere o _ => if a.parallel (o - c) then pure (some (0, (o - c).dot k)) else throw "a rim of a ball off its axis"
          | .torus o d R _ => if a.parallel d && a.parallel (o - c) then pure (some (R, (o - c).dot k)) else throw "a rim of a ring off its axis"
          | .plane m _ => if m.parallel a then pure none else throw "a rim aslant to its face"
          | .cyl o d _ | .cone o d _ => if a.parallel d && a.parallel (o - c) then pure none else throw "a rim off its face's axis"
          | _ => throw s!"a rim of a {s.kind}"
        return (⟨flat i, flat n, centre⟩ : Side)
      let (x', y') := (← side s n i, ← side t m j)
      let convex := if (m.dot i).isZero then bendsIn (rho, 0) x' y' else convex
      return some ⟨(rho, 0), x', y', convex, some (c, (u.cross v).smul (u.dot u).inv), (c, out, k), ends, none, (us, ut), side⟩
    | .ellipse c u w =>
      let (u, w) ← squared u w
      let a := u.cross w
      let k := a.smul (← rootOf "an axis" (a.dot a)).inv
      let far ← rootOf "a rim's half axis" (u.dot u)
      let out := u.smul far.inv
      -- We take the cross-section at the end of the longer semi-axis, where the edge runs along the shorter. It goes
      -- around `u × w` as before.
      let sides ← (← e.uses.mapM (beside b e (c + u) w)).mapM
        fun (s, n, i) => do
          match s with
          | .plane m _ => if !m.parallel a then throw "an elliptic rim aslant to its face"
          | .tube .. => if !(n.dot a).isZero then throw "an elliptic rim aslant to its face"
          | _ => throw s!"an elliptic rim of a {s.kind}"
          return (s, (⟨(i.dot out, i.dot k), (n.dot out, n.dot k), none⟩ : Side))
      let [(s, x), (t, y)] := sides | throw "an edge of more faces than two"
      let (x, y) := if first t && !first s then (y, x) else (x, y)
      return some ⟨(far, 0), x, y, convex, some (c, k), (c, out, k), ends, some (u, w), (us, ut),
        fun _ _ _ => throw "a round rolled on past an elliptic edge's faces"⟩
    | .beside .. => throw "a rim that is an ellipse's parallel"
    | .bow .. => throw "a rim that is a conic"
    | .cube .. => throw "a rim that is a cubic"
    | .traced _ | .crossed .. => throw "a rim that is no circle"
  if l.isEmpty then throw "no such edge"
  return l

/-- `c.conic a b w2` is the surface tangent to both faces at the cross-section points `a` and `b` and curving
between them as a conic. The conic's middle control point is the edge, with weight `√w2`, and the conic is swept
around the axis or along the edge. -/
def Corner.conic (c : Corner) (a b : P2) (w2 : Surd) : Res Surf := do
  if c.oval.isSome then throw "a conic along an elliptic edge is not done"
  if c.first.centre.isSome || c.second.centre.isSome then throw "a conic beside a round face is not done"
  let (p, i, n) := c.frame
  if c.axis.isSome then return .turned p n (Conic.blend a c.at_ b w2)
  let at_ := fun (x : P2) => p + i.smul x.1 + n.smul x.2
  bent at_ a c.at_ b w2

/-- `c.half a b` is the region left of the line from `a` to `b` in the cross-section, swept around or along. It is
`none` where the two ends coincide. -/
def Corner.half (c : Corner) (a b : P2) : Res (Option (Surf × Bool)) := do
  if a == b then return none
  if let some (u, w) := c.oval then
    let (o, _, k) := c.frame
    let far := c.at_.1
    -- The region is `x α + z β ≤ γ`, where `x` is the distance out from the centre at the end of the longer
    -- semi-axis.
    let (α, β) := (b.2 - a.2, a.1 - b.1)
    let γ := α * a.1 + β * a.2
    if α.isZero then return some (.plane (k.smul β) (β * k.dot o + γ), false)
    if β.isZero then
      return some (← if a.1 == far then pure (Surf.tube o u w) else Solid.Surf.huskOut o u (vec 0 0 0) w false 0 (a.1 - far), α.sign < 0)
    return some (.eave (o + k.smul ((γ - α * far) / β)) u w (k.smul (far * α / β)), α.sign < 0)
  match c.axis with
  | some (o, k) =>
    let some s := turnedSide a b | return none
    let .prim [(s, f)] _ ← onAxis o k (prim [s] none) | throw "a side lost"
    return some (s, f)
  | none =>
    let (o, i, n) := c.frame
    let m := i.smul (b.2 - a.2) - n.smul (b.1 - a.1)
    return some (.plane m (m.dot (o + i.smul a.1 + n.smul a.2)), false)

/-- `c.disc o r` is the disc of radius `r` about the point `o` of the cross-section, swept around or along. -/
def Corner.disc (c : Corner) (o : P2) (r : Surd) : Res Surf := do
  if let some (u, w) := c.oval then
    let (p, _, k) := c.frame
    let off := o.1 - c.at_.1
    if !(off * off - r * r).isZero then throw "a round along an elliptic edge that does not touch its wall there"
    if (w.dot w - r * c.at_.1).sign < 0 then throw "a round along an elliptic edge wider than where that bends the most"
    return .bead (p + k.smul o.2) u w (k.smul r) (off.sign > 0)
  match c.axis with
  | some (p, k) =>
    let len ← rootOf "an axis" (k.dot k)
    let q := p + k.smul (o.2 / len)
    return if o.1.isZero then .sphere q (r * r) else .torus q k o.1 r
  | none =>
    let (p, i, n) := c.frame
    return .cyl (p + i.smul o.1 + n.smul o.2) (i.cross n) (r * r)

/-- `c.between l s` is the union of the parts `s`, made from the cross-section points `l` carried along the edge or
around it, limited to between its two stops. -/
def Corner.between (c : Corner) (l : List P2) (s : List Solid) : Res Solid := do
  let box := fun (l : List Box) => joinBoxes l
  let (limit, box) : (Solid → Res Solid) × Option Box ← match c.ends, c.axis with
    | some (x, y), none => do
      let (_, i, n) := c.frame
      -- A cross-section point continues as far as the first of the faces there.
      let reach := fun (t : Stop) => do
        let on := t.faces.flatMap fun (s, _) => l.filterMap fun q =>
          let f : JetF := s.poly (alongF (P3.float (t.at_ + i.smul q.1 + n.smul q.2)) (P3.float t.on) ⟨0, 0, 0⟩)
          let l := if f.c2.abs < 1e-9 * f.c1.abs then [-f.c0 / f.c1] else
            let h := (max 0 (f.c1 * f.c1 - 4 * f.c2 * f.c0)).sqrt
            [(-f.c1 - h) / (2 * f.c2), (-f.c1 + h) / (2 * f.c2)]
          match (l.filter (· > -1e-9)).mergeSort (· ≤ ·) with
          | [] => none
          | x :: rest => some (x, rest.head?)
        -- It does not continue as far as where it reaches one again.
        let far := on.foldl (fun m x => max m x.1) 0
        let next := on.foldl (fun m x => min m (x.2.getD (2 * x.1 + 1))) (2 * far + 1)
        return if t.faces.isEmpty then t.at_ else t.at_ + t.on.smul (Surd.ofRat (floatRat ((far + max far next) / 2)))
      let (p, q) := (← reach x, ← reach y)
      let sides := [(Surf.plane x.on (x.on.dot p), false), (Surf.plane y.on (y.on.dot q), false)] ++ x.faces ++ y.faces ++ x.beside ++ y.beside
      pure (fun s => .ok (s ∩ prim sides none), box (l.flatMap fun r => [p, q].map fun z => Box.point (z + i.smul r.1 + n.smul r.2)))
    | ends, some (o, k) => do
      if let some (u, w) := c.oval then
        if ends.isSome then throw "a part of an elliptic rim is not done"
        let off := l.foldl (fun m z => max m (max (up (z.1 - c.at_.1).abs) (up z.2.abs))) 0
        if l.any fun z => (u.dot u - w.dot w).sign != 0 && (w.dot w - (c.at_.1 - z.1) * c.at_.1).sign < 0 then
          throw "an elliptic rim worked past where its normals meet"
        return unions (s.map fun s => match s with | prim l _ => prim l (some ((Curve.roundBox o u w).grow off)) | s => s)
      let big := fun (f : P2 → Surd) => l.foldl (fun m x => max m (up (f x).abs)) 0
      let box := if c.first.centre.isNone && c.second.centre.isNone then
          -- Straight sides lie within the circles their vertices sweep.
          joinBoxes (l.map fun z => Curve.discBox (o + k.smul z.2) k z.1)
        else some ((Box.point o).grow (big (·.1) + big (·.2)))
      match ends with
      | none => pure (pure, box)
      | some (x, y) =>
        -- Where it does not end perpendicularly, it continues halfway round to its other end, and the faces there end
        -- it.
        let turns := fun (p : P3) =>
          let u := x.at_ - o; let r := (u.dot u).inv; let w := p - o
          ((w.dot u * r, w.dot (k.cross u) * r) : Surd × Surd)
        let back := fun ((a, b) : Surd × Surd) => let u := x.at_ - o; o + u.smul a + (k.cross u).smul b
        let some m := LeanKernel.between (turns y.at_) (1, 0) | throw "a rim with no rest"
        let p := if x.faces.isEmpty then x.at_ else back m
        let q := if y.faces.isEmpty then y.at_ else back m
        let all := x.faces ++ y.faces ++ x.beside ++ y.beside
        let faces := fun (s : Solid) => if all.isEmpty then s else s ∩ prim all none
        -- No point of the arc from `p` to `q` is further from its chord than its midpoint is. Past half a turn, this
        -- distance is measured from the chord's own midpoint. No point of the cross-section is further from the edge
        -- than twice its vertices are.
        let box := if !x.faces.isEmpty && !y.faces.isEmpty then box else
          let m := (p + q).smul (Surd.ofRat (1 / 2)) - o
          let d := Iv.sqrtOfSquare (.ofSurd (m.dot m))
          let less := decide ((k.dot ((p - o).cross (q - o))).sign ≥ 0)
          let bulge : Rat := up c.at_.1 + (if less then -d.lo else d.hi)
          let aside : Rat := l.foldl (fun (m : Rat) (z : P2) => max m (up (z.1 - c.at_.1).abs + up (z.2 - c.at_.2).abs)) 0
          some (((Box.point p).join (Box.point q)).grow (bulge + 2 * aside))
        pure (fun s => if !x.faces.isEmpty && !y.faces.isEmpty then .ok (faces s) else do return faces (← wedge o k p q s), box)
    | none, none => throw "an edge with no ends"
  limit (unions (s.map fun s => match s with | prim l _ => prim l box | s => s))

/-- `c.apply solid a b keep` is `solid` minus the region between the chord `a b` of a convex edge and the edge,
except what is in `keep`. At a concave edge, that region is filled instead. The point `a` is on the edge's first face.
The change stays along the edge, from one end to the other, and the rest of the solid is kept. -/
def Corner.apply (c : Corner) (solid : Solid) (a b : P2) (keep : Option Surf) (va vb : List (P2 × Side) := []) :
    Res Solid := do
  let p := c.at_
  -- Where both are the edge itself, its faces continue smoothly into each other, and there is nothing to remove or
  -- fill.
  if a == p && b == p then return solid
  -- We order the points so that the edge lies to the left of the line from `a` to `b`.
  let ((a, s, va), (b, t, vb)) := if left a b p < 0 then ((b, c.second, vb), (a, c.first, va)) else ((a, c.first, va), (b, c.second, vb))
  -- Each side's pieces, from the edge out: where the shape rolled on past a face, it runs on along the next.
  let path := fun (s : Side) (v : List (P2 × Side)) (x : P2) =>
    let at_ := p :: v.map (·.1); (at_.zip (v.map (·.1) ++ [x])).zip (s :: v.map (·.2))
  let (ps, pt) := (path s va a, path t vb b)
  -- The cross-section is a fan of triangles from the edge, one beyond each piece that does not start there.
  let triangle := fun (x y : P2) => do
    if left x y p = 0 then return none
    let (x, y) := if left x y p < 0 then (y, x) else (x, y)
    return some (prim (← [(x, y), (y, p), (p, x)].filterMapM fun (u, w) => c.half u w) none)
  let flat ← ((a, b) :: (ps ++ pt).filterMap fun ((x, y), _) => if x == p then none else some (x, y)).filterMapM
    fun (x, y) => triangle x y
  -- Where a face is curved, we add the region between it and its own chord.
  let bulge := fun (s : Side) (x y z : P2) => do
    let some o := s.centre | return none
    if left x y o * left x y z ≤ 0 then return none
    let w := (x.1 - o.1, x.2 - o.2)
    let some side ← c.half y x | return none
    return some (prim [side, (← c.disc o (← rootOf "an arc's radius" (dot2 w w)), false)] none)
  let bulges := (← pt.mapM fun ((x, y), s) => bulge s y x a) ++ (← ps.mapM fun ((x, y), s) => bulge s x y b)
  let all ← c.between (a :: b :: p :: (va ++ vb).map (·.1)) (flat ++ bulges.filterMap id)
  let piece := match keep with
    | none => all
    | some s => all \ prim [(s, false)] none
  return if c.convex then solid \ piece else solid ∪ piece

/-- `s.without p` is whether the recipe `s` is shown not to contain the point that the small step `p` from a point
reaches, not even on its boundary. -/
def without : Solid → V3 Jet → Bool
  | prim sides _, p => sides.any fun (s, flip) => if flip then s.sideJet p < 0 else s.sideJet p > 0
  | union a b, p => a.without p && b.without p
  | inter a b, p => a.without p || b.without p
  | diff a b, p => a.without p || within b p
  | refused _, _ => true
where
  /-- Whether the recipe is shown to contain the point, with everything around it. -/
  within : Solid → V3 Jet → Bool
    | prim sides _, p => sides.all fun (s, flip) => if flip then s.sideJet p > 0 else s.sideJet p < 0
    | union a b, p => within a p || within b p
    | inter a b, p => within a p && within b p
    | diff a b, p => within a p && b.without p
    | refused _, _ => false


/-- `c.spans solid p` gives the points at which to test an edge's new shape along a straight edge. The line through `p`
parallel to the edge, between the edge's two ends, is cut by the surfaces that `solid` is made of, and the points are the
middles of the pieces. Within one piece the solid neither starts nor stops on the line, so one point decides the whole
piece. For an edge that is not straight, or where a crossing cannot be found, the only point is `p` itself. -/
def Corner.spans (c : Corner) (solid : Solid) (p : P3) : List P3 :=
  match c.axis, c.oval, c.ends with
  | none, none, some (x, y) =>
    let w := y.at_ - x.at_
    let ww := w.dot w
    let (lo, hi) := (w.dot (x.at_ - p) / ww, w.dot (y.at_ - p) / ww)
    match (surfsOf solid).mapM (fun s => (Curve.line p w).meets s) with
    | .ok found =>
      let ts := (found.filterMap id).flatten.filterMap fun t => match t with
        | .t t => if lo.lt t && t.lt hi then some t else none
        | _ => none
      let ts := (ts.foldl (fun acc t => if acc.any (· == t) then acc else t :: acc) []).mergeSort fun a b => a.le b
      let cuts := lo :: ts ++ [hi]
      (cuts.zip (cuts.drop 1)).map fun (a, b) => p + w.smul ((a + b) * Surd.ofRat (1 / 2))
    | .error _ => [p]
  | _, _, _ => [p]

/-- `c.fits before after a b` refuses where an edge's new shape, which meets its first face at `a` and its second at `b`,
reaches one of its two faces nowhere along the edge. That is the case if, at every point of the line along which the
shape should meet that face (`Corner.spans`), there was no solid, or the change at another edge leaves no solid from there
on, toward the other of the two cross-section points or, at a concave edge, toward the edge, now filled. It is also the
case where the face ended before the shape reached it, so that the shape only meets the surface the face lies on: there
a step along the face's cross-section toward the edge, and then into the solid, leaves it, or then out of it, stays in.
Where the line crosses a hole, the shape runs across the hole's mouth and is bounded by the face on either side of it.
A side that `ranOn` holds for keeps to the surface past its face's end on purpose (`Corner.rolled`), and is not
checked. -/
def Corner.fits (c : Corner) (before after : Solid) (a b : P2) (sa : P2 × Side := (c.at_, c.first))
    (sb : P2 × Side := (c.at_, c.second)) (ranOn : Bool × Bool := (false, false)) : Res Unit := do
  let (o, i, n) := c.frame
  let at_ := fun (q : P2) => o + i.smul q.1 + n.smul q.2
  let in3 := fun (q : P2) => i.smul q.1 + n.smul q.2
  let none_ := vec 0 0 0
  for (x, (from_, s), y, ran) in [(a, sa, b, ranOn.1), (b, sb, a, ranOn.2)] do
    let (p, q) := (at_ x, if c.convex then at_ y else at_ c.at_)
    -- The face's outward normal at `x`, which on a curved face points the way it does at the edge, and the step along
    -- the cross-section toward the edge: `x + ε t + ε² bend` stays on it, as on an arc about `m`, with `|t| = |x - m|`.
    let (out, t, bend) : P2 × P2 × P2 := match s.centre with
      | none => (s.out, s.into, (0, 0))
      | some m =>
        let w := (x.1 - m.1, x.2 - m.2)
        let out := if (dot2 s.out (from_.1 - m.1, from_.2 - m.2)).sign < 0 then (-w.1, -w.2) else w
        let t := if (dot2 (-w.2, w.1) (from_.1 - x.1, from_.2 - x.2)).sign < 0 then (w.2, -w.1) else (-w.2, w.1)
        (out, t, (-w.1 * Surd.ofRat (1 / 2), -w.2 * Surd.ofRat (1 / 2)))
    let t := if x == from_ then (0, 0) else if s.centre.isNone then (-t.1, -t.2) else t
    let onFace := fun (p' : P3) (k : Surd) => Surf.along p' (in3 t) (in3 (bend.1 + out.1 * k, bend.2 + out.2 * k))
    if !ran && (c.spans before p).all fun p' =>
        before.without (Surf.along p' none_ none_) || after.without (Surf.along p' (q - p) none_) ||
          before.without (onFace p' (-1)) || without.within before (onFace p' 1) then
      throw s!"an edge worked wider than its faces, at {p}"

/-- `s.bevelledEach bevels first` chamfers, for each `(b, pick)` in `bevels`, the edges that `pick` selects by `b`,
all found on the one boundary of `s`. The predicate `first` holds for the face each chamfer is measured from first. -/
def bevelledEach (s : Solid) (bevels : List (Bevel × (P3 → Bool))) (first : Surf → Bool) : Res Solid := do
  let brep ← Brep.make s
  let l ← bevels.flatMapM fun (b, pick) => do
    (← corners' brep pick first).mapM fun c => do return (c, ← b.ends c.at_ c.first c.second)
  let made ← l.foldlM (init := s) fun s (c, x, y) => c.apply s x y none
  for (c, x, y) in l do c.fits s made x y
  return made

/-- `s.bevelled pick first b` chamfers the edges that `pick` selects. The predicate `first` holds for the face each
chamfer is measured from first. -/
def bevelled (s : Solid) (pick : P3 → Bool) (first : Surf → Bool) (b : Bevel) : Res Solid :=
  s.bevelledEach [(b, pick)] first

/-- `s.bevelledTo pick first b` chamfers the straight edges between planar faces that `pick` selects. Each is cut
back straight between the points of a chamfer at one end and those of a chamfer at the other. The function `b` gives
each end's chamfer from the position of that end. -/
def bevelledTo (s : Solid) (pick : P3 → Bool) (first : Surf → Bool) (b : P3 → Bevel) : Res Solid := do
  let l ← corners' (← Brep.make s) pick first
  let l ← l.mapM fun c => do
    let (some (x, y), none, none, none) := (c.ends, c.axis, c.first.centre, c.second.centre) | throw "a bevel that grows is along a straight edge between flat faces"
    if !(x.faces.isEmpty && y.faces.isEmpty) then throw "a bevel that grows along an edge that does not end square"
    let at_ := fun (p : P3) => do return (p, ← (b p).ends c.at_ c.first c.second)
    return (c, ← at_ x.at_, ← at_ y.at_)
  let half := Surd.ofRat (1 / 2)
  let made ← l.foldlM (init := s) fun s (c, (p, a, b), (q, a', b')) => do
    let (_, i, n) := c.frame
    let on := fun (p : P3) (x : P2) => p + i.smul x.1 + n.smul x.2
    let (k, l, k', l') := (on p a, on p b, on q a', on q b')
    let side := fun (n p : P3) => (Surf.plane n (n.dot p), false)
    -- The cut is planar where the four points are coplanar.
    let (mid, along, over, bend) := ((k + l + k' + l').smul (half * half), (k' + l' - k - l).smul (half * half), (l + l' - k - k').smul (half * half),
      (l' - k' - l + k).smul (half * half))
    let cut := if (along.dot (over.cross bend)).isZero then
        let m := (l - k + (l' - k')).cross (k' - k + (l' - l)); Surf.plane m (m.dot (if k == l then k' else k))
      else .saddle mid along over bend
    let within := cut.side ((p + q).smul half)
    if within = 0 then throw "a bevel that takes nothing"
    let out := fun (f : Side) => (i.smul f.out.1 + n.smul f.out.2).smul (if c.convex then 1 else -1)
    let part := prim [side (out c.first) p, side (out c.second) p, side (p - q) p, side (q - p) q, (cut, within > 0)]
      (joinBoxes ([p, q, k, l, k', l'].map Box.point))
    return if c.convex then s \ part else s ∪ part
  for (c, (_, a, b), (_, a', b')) in l do
    let mid := fun (x y : P2) => (((x.1 + y.1) * half, (x.2 + y.2) * half) : P2)
    c.fits s made (mid a a') (mid b b')
  return made

/-- `s.blended pick first b w2` shapes each edge that `pick` selects to a conic tangent to its faces where a
chamfer's two ends would be. The number `w2` is the square of the weight of the conic's middle control point. A `w2`
of one half gives a quarter ellipse at a right-angled edge, and 1 gives a parabola. -/
def blended (s : Solid) (pick : P3 → Bool) (first : Surf → Bool) (b : Bevel) (w2 : Surd) : Res Solid := do
  if w2.sign ≤ 0 then throw "a pole's weight that is not above zero"
  let l ← (← corners' (← Brep.make s) pick first).mapM fun c => do return (c, ← b.ends c.at_ c.first c.second)
  let made ← l.foldlM (init := s) fun s (c, x, y) => do c.apply s x y (some (← c.conic x y w2))
  for (c, x, y) in l do c.fits s made x y
  return made

/-- `cornered at_ r convex faces ways` is what a ball of radius `r` leaves beyond it, or fills, at a vertex of three
planar faces whose edges it has rolled along. This region lies beyond the planes through the ball's centre
perpendicular to each edge. -/
def cornered (at_ : P3) (r : Surd) (convex : Bool) (faces : List P3) (ways : List P3) : Option Solid :=
  match faces with
  | [a, b, c] =>
    let det := a.dot (b.cross c)
    if det.isZero then none else
      let o := at_ + (b.cross c + c.cross a + a.cross b).smul ((if convex then -r else r) / det)
      let side := fun (n : P3) (p : P3) => (Surf.plane n (n.dot p), false)
      some (prim (ways.map (fun d => side (-d) o) ++ faces.map fun n => side (if convex then n else -n) at_) ((Box.point at_).join (Box.point o) |>.grow (up r))
        \ prim [(.sphere o (r * r), false)] none)
  | _ => none

/-- `swung p r d d' l l'` is what a ball of radius `r` leaves beyond it at a vertex `p` where two convex edges it has
rolled along share a planar face across a reflex corner of that face. Each edge continues past `p` in direction `d` or
`d'`, and `l` and `l'` are the outward normals of its two faces. The ball's centre swings round the concave edge between
the two other faces, on a circle of radius `r` in the plane `r` within the shared face. So it leaves the part of the
cylinder of radius `r` about that edge that lies beyond both edges' ends and between the face and that plane, outside
the horn torus the circle makes. It is a torus only where the concave edge is perpendicular to the shared face. -/
def swung (p : P3) (r : Surd) (d d' : P3) (l l' : List P3) : Res (Option Solid) := do
  let some f := l.find? (l'.contains ·) | return none
  let (some a, some b) := (l.find? (· != f), l'.find? (· != f)) | return none
  -- The corner is reflex where the second edge runs on out of the first edge's other face.
  if (a.dot d').sign ≥ 0 then return none
  if !(a.cross b).parallel f then throw "a round that swings round a concave edge aslant to its face"
  let o := p - f.smul r
  let side := fun (n q : P3) => (Surf.plane n (n.dot q), false)
  return some (prim [(.cyl p f (r * r), false), side (-d) p, side (-d') p, side f p, side (-f) o] ((Box.point p).grow (up r))
    \ prim [(.torus o f r r, false)] none)

/-- The ends of the edge `e`, each with the direction out of the edge there. -/
def _root_.LeanKernel.Edge.outs (e : Edge) : List (P3 × P3) := match e.ends with
  | some (x, y) => [(e.curve.point x, -(e.curve.way x)), (e.curve.point y, e.curve.way y)]
  | none => []

/-- Whether the edge `h` runs on from the edge `e` within the angle whose cosine is `k`: from an end of `e`, in a
direction at most that angle from the one `e` leaves it in. With `k = 1`, only in that direction. -/
def _root_.LeanKernel.Edge.runsOn (k : Rat) (e h : Edge) : Bool :=
  e.outs.any fun (p, d) => h.outs.any fun (q, w) => p == q &&
    let c := -(d.dot w)
    decide (c.sign > 0) && decide ((c * c - d.dot d * w.dot w * Surd.ofRat (k * k)).sign ≥ 0)

/-- `chained k alike start among` is the edges `start`, with the edges of `among` that run on from one of them within
the angle whose cosine is `k` and are `alike` it, and so on from those. -/
def chained (k : Rat) (alike : Edge → Edge → Bool) (start among : List Edge) : List Edge := go among.length start
where go : Nat → List Edge → List Edge
  | 0, l => l
  | n + 1, l => match among.find? fun h => !(l.any (·.mark == h.mark)) && l.any fun e => e.runsOn k h && alike e h with
    | some h => go n (h :: l)
    | none => l

/-- `c.past b u from_ s x` is where the face `u`, whose cross-section `s` runs from `from_`, ends before it reaches the
point `x` of its cross-section: the point where it ends, nearest `from_`, and the face that runs on from there, with its
cross-section, and whether the boundary turns there the other way from the corner. That is where an edge of the face
lies along the corner's edge, as a circle about the same axis or a parallel line, and crosses the cross-section between
the two. It is `none` where the face reaches `x`. The boundary turns there as the next face leans from the way back
along this one, or, where it runs on smoothly, as it bends: toward the solid's inside where its centre is. -/
def Corner.past (c : Corner) (b : Brep) (u : Use) (from_ : P2) (s : Side) (x : P2) :
    Res (Option (P2 × Use × Side × Bool)) := do
  let (o, i, n) := c.frame
  let flat := fun (w : P3) => ((w.dot i, w.dot n) : P2)
  let between := fun (q : P2) => match s.centre with
    | none => (dot2 (q.1 - from_.1, q.2 - from_.2) (x.1 - from_.1, x.2 - from_.2)).sign > 0 &&
        (dot2 (q.1 - x.1, q.2 - x.2) (from_.1 - x.1, from_.2 - x.2)).sign > 0
    | some m => let l := left m from_ x; l ≠ 0 && left m from_ q == l && left m q x == l
  let found ← b.edges.filterMapM fun e => do
    let some u' := e.uses.find? (·.surf ≠ u.surf) | return none
    if !e.uses.any (·.surf = u.surf) then return none
    let p? : Option P3 ← match e.curve, c.axis with
      | .circle m _ w _ _, some _ => pure (some (m + i.smul (← rootOf "a rim's radius" (w.dot w))))
      | .line q v, none => pure (some (q + v.smul ((o - q).dot v / v.dot v)))
      | _, _ => pure none
    let some p := p? | return none
    let some at' := e.curve.at? p | return none
    if !((p - o).dot (i.cross n)).isZero then return none
    let q := flat (p - o)
    if !between q then return none
    let (t, n', i') ← beside b e p (e.curve.way at') u'
    let s' ← c.side t n' i'
    let back : P2 := match s.centre with
      | none => (-s.into.1, -s.into.2)
      | some m => let w := (q.1 - m.1, q.2 - m.2)
        if (dot2 (-w.2, w.1) (from_.1 - q.1, from_.2 - q.2)).sign < 0 then (w.2, -w.1) else (-w.2, w.1)
    let lean := (dot2 s'.out back).sign
    let convex : Bool := if lean ≠ 0 then decide (lean < 0) else match s'.centre with
      | some m => decide ((dot2 s'.out (m.1 - q.1, m.2 - q.2)).sign < 0)
      | none => !c.convex
    -- Only an earlier round, which runs on smoothly, is one the disc may keep to the surface past.
    if lean ≠ 0 && convex == c.convex then return none
    return some (q, u', s', convex != c.convex)
  let far := fun (y : P2 × Use × Side × Bool) => dot2 (y.1.1 - from_.1, y.1.2 - from_.2) (y.1.1 - from_.1, y.1.2 - from_.2)
  return found.foldl (fun m y => match m with | some x => if Surd.lt (far y) (far x) then some y else some x | none => some y) none

/-- `c.rolled b r` is the disc of radius `r` that `touching` finds at the corner, rolled on past the end of either face
as far as it must: its centre, its two points of tangency, each side's faces past the edge's own, by where they start,
and whether each side ran on past its face instead. Where the boundary turns at the face's end the other way from the
corner, as at a step, the disc rolls onto the next face if it touches that face beyond the turn, and otherwise rides
the turn itself, a circle of no radius. A side that rides a turn comes back onto the face before it, and stays there,
where the disc, as the other side moves on, reaches that face short of the turn. Where the face ends smoothly in a round
that turns the same way, the disc keeps to the surface the face lies on, as if the face ran on, and the solid is cut
back by both rounds. Each face it rolls onto starts further from the edge at one of the boundary's edges, so there are
no more steps than twice the edges. -/
def Corner.rolled (c : Corner) (b : Brep) (r : Surd) :
    Res (P2 × P2 × P2 × List (P2 × Side) × List (P2 × Side) × Bool × Bool) :=
  go (2 * b.edges.length) ([], false, false) ([], false, false)
where
  /-- Each side's faces past the edge's own, whether it ran on, and whether it is held, having ran on or come to rest
  on a turn. -/
  go : Nat → List (P2 × Use × Side) × Bool × Bool → List (P2 × Use × Side) × Bool × Bool →
      Res (P2 × P2 × P2 × List (P2 × Side) × List (P2 × Side) × Bool × Bool)
    | fuel, (va, ra, ha), (vb, rb, hb) => do
      let (pa, ua, sa) := va.getLast?.getD (c.at_, c.uses.1, c.first)
      let (pb, ub, sb) := vb.getLast?.getD (c.at_, c.uses.2, c.second)
      let strip := fun (l : List (P2 × Use × Side)) => l.map fun (q, _, s) => (q, s)
      -- The disc rides the turn where it last rolled on, in place of the face beyond it.
      let rest := fun (v : List (P2 × Use × Side)) => match v.getLast? with
        | some (q, u, s) => v.dropLast ++ [(q, u, ({ s with centre := some q } : Side))]
        | none => v
      let fresh := fun (v : List (P2 × Use × Side)) (held : Bool) => !held && !v.isEmpty
      let behind := fun (v : List (P2 × Use × Side)) (x : P2) => match v.getLast? with
        | some (q, _, s) => decide ((dot2 (x.1 - q.1, x.2 - q.2) s.into).sign < 0)
        | none => false
      -- A side that rides a turn comes back onto the face before it where the disc reaches that face short of the turn:
      -- the centre then lies behind the turn along the way that face runs there.
      let short := fun (v : List (P2 × Use × Side)) (first : P2 × Side) (o : P2) => match v.reverse with
        | (q, _, s) :: rest => s.centre == some q &&
          let (f, s') : P2 × Side := (rest.head?.map fun ((f, _, s) : P2 × Use × Side) => (f, s)).getD first
          let way : P2 := match s'.centre with
            | none => s'.into
            | some m =>
              let (w, w') := ((f.1 - m.1, f.2 - m.2), (q.1 - m.1, q.2 - m.2))
              if (w.1 * s'.into.2 - w.2 * s'.into.1).sign > 0 then (-w'.2, w'.1) else (w'.2, -w'.1)
          (dot2 (o.1 - q.1, o.2 - q.2) way).sign < 0
        | [] => false
      match fuel with
      | 0 => throw "a round that rolls on past more faces than there are edges"
      | fuel + 1 =>
      match touching c.at_ sa sb r c.convex pa pb with
      | .error e =>
        if fresh va ha then go fuel (rest va, ra, true) (vb, rb, hb)
        else if fresh vb hb then go fuel (va, ra, ha) (rest vb, rb, true)
        else throw e
      | .ok (o, x, y) =>
        if short va (c.at_, c.first) o then go fuel (va.dropLast, ra, true) (vb, rb, hb)
        else if short vb (c.at_, c.second) o then go fuel (va, ra, ha) (vb.dropLast, rb, true)
        else if fresh va ha && behind va x then go fuel (rest va, ra, true) (vb, rb, hb)
        else if fresh vb hb && behind vb y then go fuel (va, ra, ha) (rest vb, rb, true)
        else
          let a ← if ha then pure none else c.past b ua pa sa x
          let b' ← if hb then pure none else c.past b ub pb sb y
          let step := fun (v : List (P2 × Use × Side) × Bool × Bool) (f : Option (P2 × Use × Side × Bool)) =>
            match f with
            | some (q, u, s, true) => (v.1 ++ [(q, u, s)], v.2)
            | some (_, _, _, false) => (v.1, true, true)
            | none => v
          match a, b' with
          | none, none => return (o, x, y, strip va, strip vb, ra, rb)
          | a, b' => go fuel (step (va, ra, ha) a) (step (vb, rb, hb) b')

/-- `s.filletedOnce b pick r` fillets the edges of `s` that `pick` selects on its boundary `b` with radius `r`, all at once, and rounds with a ball
each vertex whose three edges are all filleted. Where two convex fillets meet across a reflex corner of their common
face, the ball swings round the concave edge there. Wherever other fillets meet, they are left as they intersect. -/
def filletedOnce (s : Solid) (b : Brep) (pick : P3 → Bool) (r : Surd) : Res Solid := do
  let l ← corners' b pick fun _ => false
  let touched ← l.mapM fun c => do return (c, ← c.rolled b r)
  let made ← touched.foldlM (init := s) fun s (c, o, x, y, va, vb, _) => do c.apply s x y (some (← c.disc o r)) va vb
  for (c, _, x, y, va, vb, ran) in touched do
    c.fits s made x y (va.getLast?.getD (c.at_, c.first)) (vb.getLast?.getD (c.at_, c.second)) ran
  let s := made
  -- We collect the ends of each straight edge between planar faces, with the directions there and the faces'
  -- outward normals.
  let tips := l.flatMap fun c => match c.ends, c.axis, c.first.centre, c.second.centre with
    | some (x, y), none, none, none =>
      let (_, i, n) := c.frame
      let out := [c.first, c.second].map fun s => i.smul s.out.1 + n.smul s.out.2
      [(x, c.convex, out), (y, c.convex, out)]
    | _, _, _, _ => []
  let places := tips.foldl (fun acc (t, _) => if acc.contains t.at_ then acc else t.at_ :: acc) ([] : List P3)
  places.foldlM (init := s) fun s p => do
    let here := tips.filter fun (t, _) => t.at_ == p
    let faces := here.foldl (fun acc (_, _, l) => l.foldl (fun acc n => if acc.any (· == n) then acc else n :: acc) acc) ([] : List P3)
    match here with
    | [(_, k, _), (_, k', _), (_, k'', _)] => if k != k' || k != k'' then return s else
      match cornered p r k faces (here.map (·.1.on)) with
      | some x => return if k then s \ x else s ∪ x
      | none => return s
    | [(t, true, l), (t', true, l')] => return match ← swung p r t.on t'.on l l' with
      | some x => s \ x
      | none => s
    | _ => return s

/-- `s.filleted pick r chain` fillets the edges that `pick` selects with radius `r`, as `filletedOnce` does, and the
edges of the same convexity that run on from them within the angle whose cosine is `chain`, along which the ball rolls
on: by default only those that run on smoothly. Where both concave and convex edges are picked, the concave ones are filled first and the convex ones rounded after, since the order
changes the result. The convex ones are then the edges on their curves, by their points, and the edges the fills made that run on from
those, as round a filled concave edge's end. -/
def filleted (s : Solid) (pick : P3 → Bool) (r : Surd) (chain : Rat := 1) : Res Solid := do
  if r.sign ≤ 0 then throw "a round of no radius"
  let b ← Brep.make s
  let convex := fun (e : Edge) => match corners' b (· == e.mark) fun _ => false with
    | .ok [c] => some c.convex
    | _ => none
  let held := chained chain (fun e h => convex e == convex h) (b.edges.filter (pick ·.mark)) b.edges
  let pick := fun p => held.any (·.mark == p)
  let l ← corners' b pick fun _ => false
  if l.all (·.convex) || l.all (!·.convex) then return ← s.filletedOnce b pick r
  -- `corners'` keeps every edge picked, in order.
  let picked := (b.edges.filter (pick ·.mark)).zip l
  let filled ← s.filletedOnce b (fun p => picked.any fun (e, c) => !c.convex && e.mark == p) r
  let curves := (picked.filter (·.2.convex)).map (·.1.curve.key)
  let b' ← Brep.make filled
  let made := b'.edges.filter fun e => !b.edges.any (·.curve.key == e.curve.key)
  let round := chained 1 (fun _ _ => true) (b'.edges.filter fun e => curves.contains e.curve.key) made
  filled.filletedOnce b' (fun p => round.any (·.mark == p)) r

/-- `s.eased pick r` fillets the straight edges between planar faces that `pick` selects, each with a radius varying
linearly from the value of `r` at one end to its value at the other. The cross-sections perpendicular to the edge are
circles tangent to both faces, so the fillet is made of lines that all meet where the radius would reach zero. -/
def eased (s : Solid) (pick : P3 → Bool) (r : P3 → Surd) : Res Solid := do
  let l ← corners' (← Brep.make s) pick fun _ => false
  l.foldlM (init := s) fun s c => do
    let (some (x, y), none, none, none) := (c.ends, c.axis, c.first.centre, c.second.centre) | throw "a round that grows is along a straight edge between flat faces"
    let (_, i, n) := c.frame
    let [a, b] := [c.first, c.second].map fun f => i.smul f.out.1 + n.smul f.out.2 | throw "an edge of two faces"
    let (p, q, e, f) := if (r x.at_).lt (r y.at_) then (x.at_, y.at_, r x.at_, r y.at_) else (y.at_, x.at_, r y.at_, r x.at_)
    if e.sign < 0 || e == f then throw "a round that grows from one radius, not below nothing, to another"
    -- From the wider end we find the circle's centre there, and the point where the radius reaches zero.
    let way := q - p
    let tip := q - way.smul (f / (f - e))
    let within : Surd := if c.convex then -1 else 1
    let mid := (a + b).smul (within * f / (1 + a.dot b))
    let foot := a.smul (within * f)
    let side := fun (n p : P3) => (Surf.plane n (n.dot p), false)
    -- The region between the circle and the edge lies beyond the plane through the two lines where the circle
    -- touches the faces.
    let past := (a + b).smul within
    let touch := q + mid - foot
    let chord := past - way.smul (past.dot (touch - tip) / way.dot (touch - tip))
    let part := prim [side chord tip, side (a.smul (-within)) q, side (b.smul (-within)) q, side (-way) p, side way q] none
    let round := prim [(.horn tip foot ((way.cross foot).smul (← rootOf "an edge's length" (way.dot way)).inv) (q + mid - tip), false)] none
    return if c.convex then s \ (part \ round) else s ∪ (part \ round)

/-- `s.opened r` is the solid `s` with every convex edge filleted with radius `r` and every vertex rounded by a
ball. It is the union of every ball of that radius inside the solid. -/
def opened (s : Solid) (r : Surd) : Res Solid := do (← s.shrunk r).grown r
/-- `s.filled r` is the solid `s` with every concave edge filled with radius `r`. -/
def filled (s : Solid) (r : Surd) : Res Solid := do (← s.grown r).shrunk r

/-! ### Faces deleted and moved -/

/-- `s.edited change` is the solid `s` with each face's surface replaced by `change`. Where `change` gives `none`,
the face is deleted, and the faces next to it are extended until they meet.

The remaining faces determine which side of the remaining surfaces is solid. Immediately inside each face is solid,
and immediately outside is not. A region of space next to no face is taken to be outside. The result must be bounded
by the remaining faces, each with the solid on the same side as before, and by no others. Otherwise it is
refused. -/
def edited (s : Solid) (change : Surf → Res (Option Surf)) : Res Solid := do
  let b ← Brep.make s
  -- We use the faces' own surfaces. Where those do not separate the solid's parts, we use all the
  -- surfaces it was built from.
  let faces := fun (b : Brep) => ((b.edges.flatMap fun e => e.uses.map fun u => (u.surf, u.out)) ++ b.whole).filterMap
    fun (i, out) => (b.surfs[i]?).map (·, out)
  let left ← (faces b).filterMapM fun (s, out) => do return (← change s).map (·, out)
  let alike := fun ((s, out) : Surf × Bool) ((t, out') : Surf × Bool) => (s.same t).any fun turned => out == (out' != turned)
  let sound := fun (made : Solid) => do
    let now := faces (← Brep.make made)
    if !(now.all (left.any <| alike ·) && left.all (now.any <| alike ·)) then throw "the faces left do not bound a solid"
    return made
  match (editedBy b change false).bind sound with
  | .ok s => return s
  | .error _ => sound (← editedBy b change true)
where editedBy (b : Brep) (change : Surf → Res (Option Surf)) (all : Bool) : Res Solid := do
  let changed ← b.surfs.mapM change
  let faces := (b.edges.flatMap fun e => e.uses.map (·.surf)) ++ b.whole.map (·.1)
  let stays := (List.range b.surfs.length).filter fun i => (all || faces.contains i) && ((changed[i]?).join).isSome
  let signs := fun (side : Surf → Int) (i : Nat) (within : Bool) => stays.mapM fun j => do
    if j = i then return (j, within)
    return (j, ← Brep.told (side (← b.surfs[j]?)))
  -- We describe the regions of space next to each edge, on each of its faces, by their sides of the remaining
  -- surfaces.
  let beside := fun (e : Edge) =>
    let places : List Curve.At := match e.ends with
      | some (.t x, .t y) => [1, 5, 9].map fun (k : Nat) => .t (x + (y - x) * Surd.ofRat (mkRat k 10))
      | some (.turn x y, .turn x' y') => ((Brep.between' (x, y) (x', y')).map fun (c, s) => .turn c s)
      | _ => (spots 1).map fun (c, s) => .turn c s
    places.flatMap fun at_ =>
      let p := e.curve.point at_
      let way := e.curve.way at_
      (e.uses.filter fun u => stays.contains u.surf).flatMap fun u =>
        match b.surfs[u.surf]? with
        | none => []
        | some s =>
          let d := (s.grad p).cross way
          let q := s.step p (if u.fwd = u.out then d else -d)
          let cell := fun within => (signs (·.sideJet q) u.surf within).map fun l => (l, decide (within = u.out))
          [cell true, cell false]
  let (by_, free) := b.edges.partition fun e => e.uses.any fun u => !stays.contains u.surf
  let wholes ← b.whole.mapM fun (i, out) => do
    match b.surfs[i]? with
    | some (.sphere c r2) =>
      let g ← Curve.mkCircle c (vec 2 2 1) r2
      return (spots 1).flatMap fun (x, y) =>
        let p := g.point (.turn x y)
        [true, false].map fun within => (signs (·.side p) i within).map fun l => (l, decide (within = out))
    | _ => return []
  let sure := (free.flatMap beside ++ wholes.flatten).filterMap id
  -- Next to a deleted face, what is seen may belong only to what that face bounded. It decides a region only
  -- where nothing else does, and only where all of it agrees.
  let rest := (by_.flatMap beside).filterMap id
  let rest := rest.filter fun (l, inside) => !sure.any (·.1 = l) && rest.all fun (m, i) => m ≠ l || i = inside
  let seen := sure ++ rest
  let cells := (seen.filter (·.2)).foldl (fun acc (l, _) => if acc.contains l then acc else l :: acc) ([] : List (List (Nat × Bool)))
  if seen.any fun (l, inside) => !inside && cells.contains l then throw "the faces left do not close"
  -- Beyond a surface that has no face facing that way, what is next to the solid is solid too, and that surface
  -- does not bound the part, provided nothing outside the solid would then fall inside it.
  let looks := fun (i : Nat) (out : Bool) =>
    (b.edges.any fun e => e.uses.any fun u => u.surf = i && u.out = out) || b.whole.contains (i, out)
  let outs := (seen.filter (!·.2)).map (·.1)
  let holds := fun (part l : List (Nat × Bool)) => part.all l.contains
  let cells := cells.foldl (init := ([] : List (List (Nat × Bool)))) fun acc l =>
    let part := l.foldl (init := l) fun part side =>
      let more := part.erase side
      if looks side.1 side.2 || outs.any (holds more) then part else more
    if acc.any (holds · part) then acc else part :: acc.filter (!holds part ·)
  let parts ← cells.mapM fun l => boxed (l.filterMap fun (i, within) =>
    ((changed[i]?).join).map fun s => (s, !within))
  if parts.isEmpty then throw "no face is left"
  return unions parts

/-! ### Sides drafted -/

/-- `s.drafted pick pull level cos sin` drafts the sides that `pick` selects by the angle with cosine `cos` and sine
`sin`, about their intersection with the plane `pull · x = level`, where `pull` is a unit vector. The sides tilt
inward as they rise along `pull`.

A surface is tilted as a whole, wherever it appears in the recipe, according to which side of it the solid's own face
has the solid on. So the result is the same however the recipe is written. -/
def drafted (s : Solid) (pick : Surf → Bool) (pull : P3) (level cos sin : Surd) : Res Solid := do
  let b ← Brep.make s
  let faces := (b.edges.flatMap fun e => e.uses.map fun u => (u.surf, u.out)) ++ b.whole
  let picked := b.surfs.zipIdx.filterMap fun (t, i) => if (written s).any fun s => pick s && (t.same s).isSome then some (t, i) else none
  let leant ← picked.filterMapM fun (t, i) => do
    let outs := faces.filterMap fun (j, out) => if i = j then some out else none
    let some out := outs.head? | return none
    if outs.any (· != out) then throw "a surface to draft with the solid on either side of it"
    return some (t, ← lean t (if out then sin else -sin))
  go leant s
where
  /-- `written s` is the list of surfaces of the recipe `s`, as they appear in it. -/
  written : Solid → List Surf
    | prim sides _ => sides.map (·.1)
    | union a b | inter a b | diff a b => written a ++ written b
    | refused _ => []
  /-- `lean s sin` is the surface `s` tilted inward as it rises, with the solid inside it. -/
  lean (s : Surf) (sin : Surd) : Res Surf := do
    match s with
    | .plane n d =>
      let len ← rootOf "a side's normal" (n.dot n)
      let n := n.smul len.inv
      if !(n.dot pull).isZero then throw "a side to draft that does not stand along the pull"
      -- The point `p` is where it meets the neutral plane, with `n · x = d` and `pull · x = level`.
      let p := n.smul (d / len) + pull.smul level
      let m := n.smul cos + pull.smul sin
      return .plane m (m.dot p)
    | .cyl c a r2 =>
      if !a.parallel pull then throw "a round side to draft that does not stand along the pull"
      let r ← rootOf "a cylinder's radius" r2
      let tan := sin / cos
      let o := c + pull.smul (level - pull.dot c)
      return .cone (o + pull.smul (r / tan)) (if tan.sign > 0 then -pull else pull) (tan * tan)
    | _ => throw s!"a {s.kind} to draft"
  go (leant : List (Surf × Surf)) : Solid → Res Solid
    | prim sides box => do
      let l := sides.map fun (s, flip) =>
        (leant.findSome? fun (t, t') => (t.same s).map fun turned => (t', flip != turned)).getD (s, flip)
      if l == sides || box.isNone then return prim l box else boxed l
    | union a b => do return union (← go leant a) (← go leant b)
    | inter a b => do return inter (← go leant a) (← go leant b)
    | diff a b => do return diff (← go leant a) (← go leant b)
    | refused why => throw why

end LeanKernel.Solid
