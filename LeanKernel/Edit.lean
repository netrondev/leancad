/-
Edges bevelled and rounded, sides drafted, faces deleted and moved.
-/
import LeanKernel.Skin
namespace LeanKernel.Solid
open LeanKernel

/-! ### Edges, in their section

Square to an edge, its two faces are lines or circles that cross at one point; a bevel is a
chord between them and a round an arc that touches both. -/

/-- A face's section at an edge: straight, or round a centre; `into` is its way from the edge, of
length one. -/
structure Side where
  into : P2
  out : P2
  centre : Option P2

def dot2 (a b : P2) : Surd := a.1 * b.1 + a.2 * b.2
def add2 (a b : P2) (t : Surd) : P2 := (a.1 + b.1 * t, a.2 + b.2 * t)

/-- The point of a side `d` from the edge in a straight line. -/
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

/-- Where a bevel goes: `d` along the first face, and as far along the second, or at an angle
(its cosine and sine) to the first. -/
inductive Bevel where
  | two (d e : Surd)
  | angle (d cos sin : Surd)

/-- A point of a side near one of it that is too many roots to go on with: to 10⁻¹⁵, so that its
place along the side is rational, as seen from `home`. -/
def Side.near (s : Side) (p q home : P2) : P2 :=
  let cut := fun (x : Surd) => mkRat ((Iv.ofSurd x).lo * (10 ^ 15 : Nat)).floor (10 ^ 15)
  match s.centre with
  | none =>
    if (s.into.1.abs - s.into.2.abs).sign > 0 then
      let x := home.1 + Surd.ofRat (cut (q.1 - home.1)); (x, p.2 + (x - p.1) * s.into.2 / s.into.1)
    else let y := home.2 + Surd.ofRat (cut (q.2 - home.2)); (p.1 + (y - p.2) * s.into.1 / s.into.2, y)
  | some c =>
    let w := (p.1 - c.1, p.2 - c.2)
    let v := (q.1 - c.1, q.2 - c.2)
    let r := ((dot2 w w).sqrt?).getD 1
    let x := (Iv.ofSurd (v.1 / r)).lo; let y := (Iv.ofSurd (v.2 / r)).lo
    let turn := fun (x y : Rat) => let t := cut (Surd.ofRat (y / (1 + x))); let d := 1 + t * t; ((1 - t * t) / d, 2 * t / d)
    let (x, y) := if x ≥ 0 then turn x y else let (x, y) := turn (-x) (-y); (-x, -y)
    (c.1 + r * Surd.ofRat x, c.2 + r * Surd.ofRat y)

/-- Whether two places of a section are of numbers to go on with: of one small root between them,
and where the line through them is turned, its slope's square rational (its length, which its cone
is measured by, is else the root of a root). -/
def plain (turned : Bool) (x y : P2) : Bool :=
  let roots := ([x.1, x.2, y.1, y.2].flatMap fun x => x.terms.map (·.1)).filter (· ≠ 1)
  let d := (y.1 - x.1, y.2 - x.2)
  (roots.all fun n => n < 1000000 && roots.all (· = n)) &&
    (!turned || d.1.isZero || d.2.isZero || (let k := d.1 / d.2; (k * k).terms.all (·.1 = 1)))

/-- The two ends of a bevel's section. -/
def Bevel.ends (b : Bevel) (turned : Bool) (p : P2) (s t : Side) : Res (P2 × P2) := do
  let (x, y) ← exact
  -- (Any more would need roots of roots further on.)
  let home := (s.centre.or t.centre).getD (0, 0)
  return if plain turned x y then (x, y) else (s.near p x home, t.near p y home)
where exact : Res (P2 × P2) := do
  match b with
  | .two d e => return (← s.chord p d, ← t.chord p e)
  | .angle d cos sin =>
    let a ← s.chord p d
    if s.centre.isSome then throw "a bevel's angle from a round face"
    -- Back toward the edge, turned toward the other face.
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
      let rounded := (Curve.roots (dot2 u u) (2 * dot2 w u) (dot2 w w - dot2 v v)).toOption.isNone
      -- (Where its root is of a root, its square is taken to 10⁻³⁰.)
      let cut := fun (x : Surd) => if rounded then Surd.ofRat (mkRat ((Iv.ofSurd x).lo * (10 ^ 30 : Nat)).floor (10 ^ 30)) else x
      let (w, u) := ((cut w.1, cut w.2), (cut u.1, cut u.2))
      let l ← Curve.roots (dot2 u u) (2 * dot2 w u) (dot2 w w - dot2 v v)
      match l.filter (·.sign > 0) with
      | x :: rest => return (a, add2 a u (rest.foldl (fun x y => if (y - x).sign < 0 then y else x) x))
      | [] => throw "a bevel that misses its face"

/-- The disc of radius `r` that touches both sides near the edge: its centre, and where it
touches them. In the solid where the edge is convex, else out of it. -/
def touching (p : P2) (s t : Side) (r : Surd) (convex : Bool) : Res (P2 × P2 × P2) := do
  let k := if convex then -r else r
  -- Each side moved by `k` along its way out: a line `n · x = d`, or a circle.
  let moved := fun (s : Side) => do
    match s.centre with
    | none => return (none, s.out, dot2 s.out p + k)
    | some c =>
      let w := (p.1 - c.1, p.2 - c.2)
      let rr ← rootOf "an arc's radius" (dot2 w w)
      let rr := if (dot2 w s.out).sign > 0 then rr + k else rr - k
      return ((some c, (0, 0), rr) : Option P2 × P2 × Surd)
  let x ← moved s
  let y ← moved t
  let onCircle := fun (n : P2) (d : Surd) (c : P2) (rr : Surd) => do
    -- Where a line meets a circle, `n` of any length.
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
  let far := fun (q : P2) => dot2 (q.1 - p.1, q.2 - p.2) (q.1 - p.1, q.2 - p.2)
  -- (Ahead of the edge, where there is a choice.)
  let way := (s.into.1 + t.into.1, s.into.2 + t.into.2)
  let ahead := places.filter fun q => (dot2 (q.1 - p.1, q.2 - p.2) way).sign > 0
  let o := match if convex && !ahead.isEmpty then ahead else places with
    | x :: rest => rest.foldl (fun x y => if (far y - far x).sign < 0 then y else x) x
    | [] => p
  let touch := fun (s : Side) => do
    match s.centre with
    | none => return add2 o s.out (-k)
    | some c =>
      let w := (o.1 - c.1, o.2 - c.2)
      let len ← rootOf "a round's touch" (dot2 w w)
      let v := (p.1 - c.1, p.2 - c.2)
      return (add2 c w ((← rootOf "an arc's radius" (dot2 v v)) / len) : P2)
  return (o, ← touch s, ← touch t)

/-- Whether the material lies between two sides that start the same way. -/
def bendsIn (p : P2) (s t : Side) : Bool :=
  let bend := fun (s : Side) => match s.centre with
    | none => ((0, 0) : P2)
    | some c => let w := (c.1 - p.1, c.2 - p.2); let k := (dot2 w w).inv; (w.1 * k, w.2 * k)
  let x := bend s; let y := bend t
  (dot2 s.out (y.1 - x.1, y.2 - x.2)).sign < 0

/-- Where an edge ends: square to it, where the next runs on from it or a face crosses it so; else at what faces
cross it, on the side it comes from. -/
structure Stop where
  at_ : P3
  /-- The way on out of the edge. -/
  on : P3
  faces : List (Surf × Bool)
  /-- Faces that it ends at and only touches, on the side it is on: what goes along it goes no further than they do. -/
  beside : List (Surf × Bool)

/-- What is there where an edge, or the curve it is part of, leaves `p` by `d`, bending by `e`. -/
def stopAt (b : Brep) (g : Edge) (p d e : P3) : Stop :=
  -- (One that only comes back the way it came, as beside a round wall that the edge touches, is no going on.)
  let goesOn := fun (w : P3) => d.parallel w && decide ((d.dot w).sign > 0)
  let runsOn := b.edges.any fun h => h.curve != g.curve && match h.ends with
    | some (x, y) => (Brep.nearly (h.curve.point x) p && goesOn (h.curve.way x)) || (Brep.nearly (h.curve.point y) p && goesOn (-(h.curve.way y)))
    | none => false
  let met := if runsOn then [] else b.surfs.zipIdx.filterMap fun (s, i) =>
    if g.uses.any (·.surf = i) || s.side p ≠ 0 then none else
      some (s, i, s.sideJet (Surf.along p (-d) e), s.sideJet (Surf.along p d e))
  let faces := met.filterMap fun (s, _, here, there) =>
    if here = there then none else some (s, (if here = 0 then decide (there < 0) else decide (here > 0)))
  let ending := b.edges.flatMap fun h => match h.ends with
    | some (x, y) => if [x, y].any fun x => Brep.nearly (h.curve.point x) p then h.uses.map (·.surf) else []
    | none => []
  let beside := met.filterMap fun (s, i, here, there) =>
    if here = there && here ≠ 0 && ending.contains i then some (s, decide (here > 0)) else none
  let square := faces.all fun (s, _) => match s with | .plane n _ => n.parallel d | _ => false
  ⟨p, d, if square then [] else faces, beside⟩

/-- An edge with what its section is made of. -/
structure Corner where
  at_ : P2
  first : Side
  second : Side
  convex : Bool
  /-- What is drawn over the section, carried to the edge: round its axis or along it. -/
  axis : Option (P3 × P3)
  frame : P3 × P3 × P3
  /-- Where it starts and where it stops, if it does. -/
  ends : Option (Stop × Stop)

/-- The place of an edge that tells it: its middle, or near that. -/
def _root_.LeanKernel.Edge.middle (e : Edge) : Curve.At :=
  match e.curve, e.ends with
  | .line .., some (.t x, .t y) => .t ((x + y) * Surd.ofRat (1 / 2))
  | .line .., _ => .t 0
  | _, some (.turn x y, .turn x' y') => ((LeanKernel.between (x, y) (x', y')).map fun ((c, s) : Surd × Surd) => Curve.At.turn c s).getD (.turn x y)
  | _, some (x, _) => x
  | _, none => .turn 1 0

/-- The point of an edge that `pick` is asked of. -/
def _root_.LeanKernel.Edge.mark (e : Edge) : P3 := e.curve.point e.middle

/-- The sections of the edges `pick` takes (told by a point of it and its two faces), the face
`first` holds put first. -/
def corners' (b : Brep) (pick : P3 → Bool) (first : Surf → Bool) : Res (List Corner) := do
  let l ← b.edges.filterMapM fun e => do
    let at_ := e.middle
    let p := e.curve.point at_
    if !pick p then return none
    let by_ ← e.uses.mapM (beside b e p (e.curve.way at_))
    let [(s, n, i), (t, m, j)] := by_ | throw "an edge of more faces than two"
    let ((s, n, i), (t, m, j)) := if first t && !first s then ((t, m, j), (s, n, i)) else ((s, n, i), (t, m, j))
    let convex := decide ((m.dot i).sign < 0)
    let ends := e.ends.map fun (x, y) =>
      let stop := fun (x : Curve.At) (back : Bool) =>
        let q := e.curve.point x; let d := e.curve.way x
        let bend := match e.curve with | .circle c .. => (c - q).smul (Surd.ofRat (1 / 2)) | _ => vec 0 0 0
        stopAt b e q (if back then -d else d) bend
      (stop x true, stop y false)
    match e.curve with
    | .line _ v =>
      -- Its section in the plane across it, along the first face and its way out.
      let flat := fun (w : P3) => ((w.dot i, w.dot n) : P2)
      let side := fun (s : Surf) (n i : P3) => do
        let centre ← match s with
          | .plane .. => pure none
          | .cyl c a _ => if a.parallel v then pure (some (flat (c - p))) else throw "an edge along a tube aslant"
          | _ => throw s!"an edge of a {s.kind} along a line"
        return (⟨flat i, flat n, centre⟩ : Side)
      let (x', y') := (← side s n i, ← side t m j)
      let convex := if (m.dot i).isZero then bendsIn (0, 0) x' y' else convex
      return some ⟨(0, 0), x', y', convex, none, (p, i, n), ends⟩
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
      return some ⟨(rho, 0), x', y', convex, some (c, (u.cross v).smul (u.dot u).inv), (c, out, k), ends⟩
    | .ellipse .. => throw "a rim that is an ellipse"
    | .traced _ => throw "a rim that is no circle"
  if l.isEmpty then throw "no such edge"
  return l

/-- What lies left of a line of the section, all round or all along: nothing to tell where its two ends are one. -/
def Corner.half (c : Corner) (a b : P2) : Res (Option (Surf × Bool)) := do
  if a == b then return none
  match c.axis with
  | some (o, k) =>
    let some s := turnedSide a b | return none
    let .prim [(s, f)] _ ← onAxis o k (prim [s] none) | throw "a side lost"
    return some (s, f)
  | none =>
    let (o, i, n) := c.frame
    let m := i.smul (b.2 - a.2) - n.smul (b.1 - a.1)
    return some (.plane m (m.dot (o + i.smul a.1 + n.smul a.2)), false)

/-- The disc about a point of the section, all round or all along. -/
def Corner.disc (c : Corner) (o : P2) (r : Surd) : Res Surf := do
  match c.axis with
  | some (p, k) =>
    let len ← rootOf "an axis" (k.dot k)
    let q := p + k.smul (o.2 / len)
    return if o.1.isZero then .sphere q (r * r) else .torus q k o.1 r
  | none =>
    let (p, i, n) := c.frame
    return .cyl (p + i.smul o.1 + n.smul o.2) (i.cross n) (r * r)

/-- What is between two stops, of some places of the section carried along the edge or round it. -/
def Corner.between (c : Corner) (l : List P2) (s : List Solid) : Res Solid := do
  let box := fun (l : List Box) => joinBoxes l
  let (limit, box) : (Solid → Res Solid) × Option Box ← match c.ends, c.axis with
    | some (x, y), none => do
      let (_, i, n) := c.frame
      -- A place of the section goes on as far as the first of the faces there.
      let reach := fun (t : Stop) => do
        let on := t.faces.flatMap fun (s, _) => l.filterMap fun q =>
          let f : JetF := s.poly (alongF (P3.float (t.at_ + i.smul q.1 + n.smul q.2)) (P3.float t.on) ⟨0, 0, 0⟩)
          let l := if f.c2.abs < 1e-9 * f.c1.abs then [-f.c0 / f.c1] else
            let h := (max 0 (f.c1 * f.c1 - 4 * f.c2 * f.c0)).sqrt
            [(-f.c1 - h) / (2 * f.c2), (-f.c1 + h) / (2 * f.c2)]
          match (l.filter (· > -1e-9)).mergeSort (· ≤ ·) with
          | [] => none
          | x :: rest => some (x, rest.head?)
        -- (And not to where it comes to one again.)
        let far := on.foldl (fun m x => max m x.1) 0
        let next := on.foldl (fun m x => min m (x.2.getD (2 * x.1 + 1))) (2 * far + 1)
        return if t.faces.isEmpty then t.at_ else t.at_ + t.on.smul (Surd.ofRat (floatRat ((far + max far next) / 2)))
      let (p, q) := (← reach x, ← reach y)
      let sides := [(Surf.plane x.on (x.on.dot p), false), (Surf.plane y.on (y.on.dot q), false)] ++ x.faces ++ y.faces ++ x.beside ++ y.beside
      pure (fun s => .ok (s ∩ prim sides none), box (l.flatMap fun r => [p, q].map fun z => Box.point (z + i.smul r.1 + n.smul r.2)))
    | ends, some (o, k) => do
      let big := fun (f : P2 → Surd) => l.foldl (fun m x => max m (up (f x).abs)) 0
      let box := some ((Box.point o).grow (big (·.1) + big (·.2)))
      match ends with
      | none => pure (pure, box)
      | some (x, y) =>
        -- (Where it does not end square it goes on half way round to its other end: the faces there end it.)
        let turns := fun (p : P3) =>
          let u := x.at_ - o; let r := (u.dot u).inv; let w := p - o
          ((w.dot u * r, w.dot (k.cross u) * r) : Surd × Surd)
        let back := fun ((a, b) : Surd × Surd) => let u := x.at_ - o; o + u.smul a + (k.cross u).smul b
        let some m := LeanKernel.between (turns y.at_) (1, 0) | throw "a rim with no rest"
        let p := if x.faces.isEmpty then x.at_ else back m
        let q := if y.faces.isEmpty then y.at_ else back m
        let all := x.faces ++ y.faces ++ x.beside ++ y.beside
        let faces := fun (s : Solid) => if all.isEmpty then s else s ∩ prim all none
        -- No place of the arc from `p` to `q` is further from its chord than its middle is (past half a turn, from the
        -- chord's own middle), and none of the section further from the edge than twice its corners are.
        let box := if !x.faces.isEmpty && !y.faces.isEmpty then box else
          let m := (p + q).smul (Surd.ofRat (1 / 2)) - o
          let d := Iv.ofSurd (m.dot m)
          let less := decide ((k.dot ((p - o).cross (q - o))).sign ≥ 0)
          let bulge : Rat := up c.at_.1 + (if less then -(Iv.sqrtLo d.lo) else Iv.sqrtHi d.hi)
          let aside : Rat := l.foldl (fun (m : Rat) (z : P2) => max m (up (z.1 - c.at_.1).abs + up (z.2 - c.at_.2).abs)) 0
          some (((Box.point p).join (Box.point q)).grow (bulge + 2 * aside))
        pure (fun s => if !x.faces.isEmpty && !y.faces.isEmpty then .ok (faces s) else do return faces (← wedge o k p q s), box)
    | none, none => throw "an edge with no ends"
  limit (unions (s.map fun s => match s with | prim l _ => prim l box | s => s))

/-- The solid without what is between the chord `a b` of a convex edge and the edge, but for what is in `keep`;
or, at a concave one, with it filled. `a` is on the edge's first face. All of it is by the edge, from its one end
to its other: what else there is of the solid stays. -/
def Corner.apply (c : Corner) (solid : Solid) (a b : P2) (keep : Option Surf) : Res Solid := do
  let p := c.at_
  -- (Where both are the edge itself its faces run on smoothly into each other: there is nothing to take or to fill.)
  if a == p && b == p then return solid
  -- (So that the edge lies to the left of the line from `a` to `b`.)
  let ((a, s), (b, t)) := if left a b p < 0 then ((b, c.second), (a, c.first)) else ((a, c.first), (b, c.second))
  let flat := prim (← [(a, b), (b, p), (p, a)].filterMapM fun (x, y) => c.half x y) none
  -- Where a face is round, what is between it and its own chord.
  let bulge := fun (s : Side) (x y z : P2) => do
    let some o := s.centre | return none
    if left x y o * left x y z ≤ 0 then return none
    let w := (p.1 - o.1, p.2 - o.2)
    let some side ← c.half y x | return none
    return some (prim [side, (← c.disc o (← rootOf "an arc's radius" (dot2 w w)), false)] none)
  let parts := flat :: [← bulge t b p a, ← bulge s p a b].filterMap id
  let all ← c.between [a, b, p] parts
  let piece := match keep with
    | none => all
    | some s => all \ prim [(s, false)] none
  return if c.convex then solid \ piece else solid ∪ piece

/-- The edges `pick` takes bevelled; `first` holds the face each bevel is measured from first. -/
def bevelled (s : Solid) (pick : P3 → Bool) (first : Surf → Bool) (b : Bevel) : Res Solid := do
  (← corners' (← Brep.make s) pick first).foldlM (init := s) fun s c => do
    let (x, y) ← b.ends c.axis.isSome c.at_ c.first c.second
    c.apply s x y none

/-- Edges bevelled each its own way, all from the one boundary: `bevels` holds each way and the
edges it takes. -/
def bevelledEach (s : Solid) (bevels : List (Bevel × (P3 → Bool))) (first : Surf → Bool) : Res Solid := do
  let b ← Brep.make s
  let l ← bevels.mapM fun (bv, pick) => do return (← corners' b pick first).map (bv, ·)
  l.flatten.foldlM (init := s) fun s (bv, c) => do
    let (x, y) ← bv.ends c.axis.isSome c.at_ c.first c.second
    c.apply s x y none

/-- What a ball of radius `r` leaves beyond it, or fills, in a corner of three flat faces whose edges it has come
along: past the planes square to each of them through its middle. -/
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

/-- The edges `pick` takes rounded to radius `r`, and by a ball each corner whose three edges all are: in what way
other rounds meet is left as they cross. -/
def filleted (s : Solid) (pick : P3 → Bool) (r : Surd) : Res Solid := do
  let l ← corners' (← Brep.make s) pick fun _ => false
  let s ← l.foldlM (init := s) fun s c => do
    let (o, x, y) ← touching c.at_ c.first c.second r c.convex
    c.apply s x y (some (← c.disc o r))
  -- (Of each straight edge between flat faces its ends, with the ways there and the faces' ways out.)
  let tips := l.flatMap fun c => match c.ends, c.axis, c.first.centre, c.second.centre with
    | some (x, y), none, none, none =>
      let (_, i, n) := c.frame
      let out := [c.first, c.second].map fun s => i.smul s.out.1 + n.smul s.out.2
      [(x, c.convex, out), (y, c.convex, out)]
    | _, _, _, _ => []
  let places := tips.foldl (fun acc (t, _) => if acc.any (Brep.nearly t.at_) then acc else t.at_ :: acc) ([] : List P3)
  return places.foldl (init := s) fun s p =>
    let here := tips.filter fun (t, _) => Brep.nearly t.at_ p
    let faces := here.foldl (fun acc (_, _, l) => l.foldl (fun acc n => if acc.any (· == n) then acc else n :: acc) acc) ([] : List P3)
    match here with
    | [(_, k, _), (_, k', _), (_, k'', _)] => if k != k' || k != k'' then s else
      match cornered p r k faces (here.map (·.1.on)) with
      | some x => if k then s \ x else s ∪ x
      | none => s
    | _ => s

/-- Every convex edge rounded to radius `r`, and every corner by a ball: every ball of that
radius in the solid, together. -/
def opened (s : Solid) (r : Surd) : Res Solid := do (← s.shrunk r).grown r
/-- Every concave edge filled to radius `r`. -/
def filled (s : Solid) (r : Surd) : Res Solid := do (← s.grown r).shrunk r

/-! ### Sides drafted -/

/-- The sides `pick` takes leaned by an angle (its cosine and sine) about where they cross the
plane `pull · x = level`, `pull` of length one: inward as they rise along it. -/
def drafted (s : Solid) (pick : Surf → Bool) (pull : P3) (level cos sin : Surd) : Res Solid :=
  go true s
where
  go (inside : Bool) : Solid → Res Solid
    | prim sides box => do
      let l ← sides.mapM fun (s, flip) => do
        if !pick s then return (s, flip)
        -- (Whether the material is on the surface's own inner side.)
        let sin := if inside != flip then sin else -sin
        match s with
        | .plane n d =>
          let len ← rootOf "a side's normal" (n.dot n)
          let n := n.smul len.inv
          if !(n.dot pull).isZero then throw "a side to draft that does not stand along the pull"
          -- A point where it crosses the neutral plane: n · x = d and pull · x = level.
          let p := n.smul (d / len) + pull.smul level
          let m := n.smul cos + pull.smul sin
          return (Surf.plane m (m.dot p), flip)
        | .cyl c a r2 =>
          if !a.parallel pull then throw "a round side to draft that does not stand along the pull"
          let r ← rootOf "a cylinder's radius" r2
          let tan := sin / cos
          let o := c + pull.smul (level - pull.dot c)
          return (Surf.cone (o + pull.smul (r / tan)) (if tan.sign > 0 then -pull else pull) (tan * tan), flip)
        | _ => throw s!"a {s.kind} to draft"
      return prim l (box.map fun b => b.grow ((b.hi.1 - b.lo.1) + (b.hi.2.1 - b.lo.2.1) + (b.hi.2.2 - b.lo.2.2)))
    | union a b => do return union (← go inside a) (← go inside b)
    | inter a b => do return inter (← go inside a) (← go inside b)
    | diff a b => do return diff (← go inside a) (← go (!inside) b)

/-! ### Faces deleted and moved -/

/-- The solid with each face's surface changed: none deletes the face, and those beside it run
on until they meet. Which side of the surfaces left is solid is told by the faces left: just
within each the solid is, just out of it not; a part of space no face is beside is taken to be
out of it. -/
def edited (s : Solid) (change : Surf → Res (Option Surf)) : Res Solid := do
  let b ← Brep.make s
  -- (By the faces' own surfaces; where those do not tell the solid's parts apart, by all that it
  -- was drawn with.)
  match editedBy b change false with
  | .error "the faces left do not close" => editedBy b change true
  | x => x
where editedBy (b : Brep) (change : Surf → Res (Option Surf)) (all : Bool) : Res Solid := do
  let changed ← b.surfs.mapM change
  let faces := (b.edges.flatMap fun e => e.uses.map (·.surf)) ++ b.whole.map (·.1)
  let stays := (List.range b.surfs.length).filter fun i => (all || faces.contains i) && ((changed[i]?).join).isSome
  let signs := fun (side : Surf → Int) (i : Nat) (within : Bool) => stays.mapM fun j => do
    if j = i then return (j, within)
    return (j, ← Brep.told (side (← b.surfs[j]?)))
  -- The parts of space beside each edge, on each of its faces: as sides of the surfaces left.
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
  -- (By a face deleted, what is seen may be of what it bounded alone: told only where no other
  -- tells, and all alike.)
  let rest := (by_.flatMap beside).filterMap id
  let rest := rest.filter fun (l, inside) => !sure.any (·.1 = l) && rest.all fun (m, i) => m ≠ l || i = inside
  let seen := sure ++ rest
  let cells := (seen.filter (·.2)).foldl (fun acc (l, _) => if acc.contains l then acc else l :: acc) ([] : List (List (Nat × Bool)))
  if seen.any fun (l, inside) => !inside && cells.contains l then throw "the faces left do not close"
  -- Beyond a surface that has no face looking that way, what is beside the solid is solid too: that surface is
  -- no side of the part, if nothing that is out of the solid comes into it so.
  let looks := fun (i : Nat) (out : Bool) =>
    (b.edges.any fun e => e.uses.any fun u => u.surf = i && u.out = out) || b.whole.contains (i, out)
  let outs := (seen.filter (!·.2)).map (·.1)
  let holds := fun (part l : List (Nat × Bool)) => part.all l.contains
  let cells := cells.foldl (init := ([] : List (List (Nat × Bool)))) fun acc l =>
    let part := l.foldl (init := l) fun part side =>
      let more := part.erase side
      if looks side.1 side.2 || outs.any (holds more) then part else more
    if acc.any (holds · part) then acc else part :: acc.filter (!holds part ·)
  let parts := cells.map fun l => prim (l.filterMap fun (i, within) =>
    ((changed[i]?).join).map fun s => (s, !within)) none
  if parts.isEmpty then throw "no face is left"
  return unions parts

end LeanKernel.Solid
