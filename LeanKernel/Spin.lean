import LeanKernel.Ops

/-!
# Swept volumes of revolution

In this file we compute exactly the region a convex polyhedron sweeps as it rotates about a line, through a full
revolution or through part of one.

At each height along the axis the solid's cross-section is a convex polygon, and the circles about the axis that meet it
are those from its nearest point to its farthest. The farthest is a vertex of the polygon, which lies on an edge of the
solid. The distance from the axis of a point on an edge is the square root of a quadratic in its height, so the region
inside the surface the edge sweeps is the inside of a quadric of revolution about the axis. The nearest point is on the
axis itself, at a vertex, or at the foot of the perpendicular from the axis to the line of a face at that height, where
that foot lies in the face. The distance of a face's line from the axis is linear in the height, so the region outside
it is the outside of a cone about the axis. The swept region is therefore what lies inside the surface some edge sweeps,
and either outside the surface some edge or face sweeps or at a height where the axis passes through the solid.

## Main definitions

* `LeanKernel.Solid.flatSides`: the half-spaces of a solid bounded by planes alone.
* `LeanKernel.Solid.cornersOf`: the vertices of a polyhedron given by its half-spaces.
* `LeanKernel.Solid.spinSides`, `LeanKernel.Solid.spin`: the region swept in a full revolution.
* `LeanKernel.Solid.spansPlane`: whether some three of some points are not on one line.
* `LeanKernel.Solid.turn`: the region swept in a rotation between two angles.

## Tags

swept volume, revolution, rotation, polyhedron, quadric of revolution, cone
-/
namespace LeanKernel.Solid

/-- `flatSides s` lists the half-spaces `n · x ≤ d` whose intersection is `s`, if `s` is bounded by planes alone, and is
`none` otherwise. -/
def flatSides : Solid → Option (List (P3 × Surd))
  | .prim l _ => l.mapM fun (s, out) => match s with
    | .plane n d => some (if out then (-n, -d) else (n, d))
    | _ => none
  | .inter a b => do return (← flatSides a) ++ (← flatSides b)
  | _ => none

/-- `span lo hi l` is the interval of heights `h` from `lo` to `hi` with `α + β h ≤ 0` for every `(α, β)` in `l`. It is
`none` if that interval is empty or a single point. -/
def span (lo hi : Surd) (l : List (Surd × Surd)) : Option (Surd × Surd) := do
  let (lo, hi) ← l.foldlM (init := (lo, hi)) fun (lo, hi) (α, β) =>
    if β.isZero then (if α.sign ≤ 0 then some (lo, hi) else none)
    else let h := -α / β; if β.sign > 0 then some (lo, if Surd.lt h hi then h else hi) else some (if Surd.lt lo h then h else lo, hi)
  if Surd.lt lo hi then some (lo, hi) else none

/-- `cornersOf sides` lists, each once, the vertices of the polyhedron bounded by the half-spaces `n · x ≤ d`: the
points where three of the planes meet that lie in every half-space. -/
def cornersOf (sides : List (P3 × Surd)) : List P3 :=
  let n := sides.length
  let inside := fun (p : P3) => sides.all fun (m, e) => (m.dot p - e).sign ≤ 0
  ((List.range n).flatMap fun i => (List.range n).flatMap fun j => (List.range n).filterMap fun k => do
    if !(i < j && j < k) then none
    let (u, du) ← sides[i]?; let (v, dv) ← sides[j]?; let (w, dw) ← sides[k]?
    let det := u.dot (v.cross w)
    if det.isZero then none
    let p := ((v.cross w).smul du + (w.cross u).smul dv + (u.cross v).smul dw).smul (1 / det)
    if inside p then some p else none).foldl (fun acc p => if acc.contains p then acc else acc ++ [p]) []

/-- `solidly l` holds when some four of the points in `l` are not coplanar. -/
def solidly : List P3 → Bool
  | [] => false
  | p :: l => match l.find? (· != p) with
    | none => false
    | some q => match l.find? fun r => !((q - p).cross (r - p) == vec 0 0 0) with
      | none => false
      | some r => l.any fun s => !((q - p).dot ((r - p).cross (s - p))).isZero

/-- `spinSides sides c a` is the region swept by the convex polyhedron bounded by `sides` in a full revolution about the
line through `c` in the direction `a`. -/
def spinSides (sides : List (P3 × Surd)) (c a : P3) : Res Solid := do
  let aa := a.dot a
  if aa.isZero then throw "a line with no way"
  -- `at_ p` is the height of the point `p` along the axis, in multiples of `a`. The square of its distance from the
  -- axis is `|p - c|² - aa · (at_ p)²`.
  let at_ := fun (p : P3) => a.dot (p - c) / aa
  let n := sides.length
  let corners := cornersOf sides
  let first :: _ := corners | throw "a solid turned whole that has no corners"
  let least := fun (f : P3 → Surd) => corners.foldl (fun m p => if Surd.lt (f p) m then f p else m) (f first)
  let (lo, hi) := (least at_, -least fun p => -(at_ p))
  let far := -least fun p => let w := p - c; -(w.dot w - aa * at_ p * at_ p)
  -- A piece is the region `ρ² ≤ p + q h + s h²` from height `lo` to `hi`. All of it lies within the cylinder that
  -- contains the swept solid, and so within `box`.
  let reach := Iv.sqrtHi (max 0 (Iv.ofSurd far).hi) + Iv.sqrtHi (Iv.ofSurd aa).hi * max (Iv.ofSurd lo).hi.abs (Iv.ofSurd hi).hi.abs
  let o := Box.point c
  let box : Box := ⟨(o.lo.1 - reach, o.lo.2.1 - reach, o.lo.2.2 - reach), (o.hi.1 + reach, o.hi.2.1 + reach, o.hi.2.2 + reach)⟩
  let one := fun (f : Surf) (lo hi : Surd) => prim [(f, false), (.plane a (a.dot c + hi * aa), false),
    (.plane (-a) (-(a.dot c + lo * aa)), false)] (some box)
  -- Where `ρ²` is constant the surface is a cylinder, and where it is the square of a linear function of `h` it is a
  -- cone, taken on each side of its apex that the heights reach.
  let piece := fun (p q s lo hi : Surd) =>
    if s.isZero && q.isZero then one (.cyl c a p) lo hi
    else if (q * q - 4 * p * s).isZero && s.sign > 0 then
      let tip := -(q / (2 * s))
      let cone := fun (up : Bool) => Surf.cone (c + a.smul tip) (if up then a else -a) (s / aa)
      if !Surd.lt lo tip then one (cone true) lo hi
      else if !Surd.lt tip hi then one (cone false) lo hi
      else one (cone false) lo tip ∪ one (cone true) tip hi
    else one (.quad c a p q s) lo hi
  let slab := fun (lo hi : Surd) => piece far 0 0 lo hi
  -- The edges: for each two faces, the two vertices on both that are farthest apart along their common line.
  let edges := (List.range n).flatMap fun i => (List.range n).filterMap fun j => do
    if i ≥ j then none
    let (u, du) ← sides[i]?; let (v, dv) ← sides[j]?
    let way := u.cross v
    let on := corners.filter fun p => (u.dot p - du).isZero && (v.dot p - dv).isZero
    let x :: rest := on | none
    let pick := fun (f : P3 → P3 → Bool) => rest.foldl (fun m p => if f p m then p else m) x
    let (p, q) := (pick fun p m => Surd.lt (way.dot p) (way.dot m), pick fun p m => Surd.lt (way.dot m) (way.dot p))
    if p == q then none else some (p, q)
  -- The surface each edge sweeps: its point at height `h` is `c + b + e h`, at squared distance `|b + e h|² - aa h²`
  -- from the axis.
  let turns := edges.filterMap fun (u, v) =>
    let (hu, hv) := (at_ u, at_ v)
    if (hu - hv).isZero then none else
      let e := (v - u).smul (1 / (hv - hu))
      let b := u - e.smul hu - c
      some (b.dot b, 2 * b.dot e, e.dot e - aa, if Surd.lt hu hv then hu else hv, if Surd.lt hu hv then hv else hu)
  -- The surface each face sweeps: the foot `f + g h` of the perpendicular from the axis to the face's line at height
  -- `h` is at squared distance `(d - n · c - h n · a)² / |n'|²` from the axis, where `n'` is the component of `n`
  -- perpendicular to `a`. It is taken at the heights where that foot lies in the face.
  let cones := sides.filterMap fun (m, d) =>
    let np := m - a.smul (m.dot a / aa)
    let np2 := np.dot np
    if np2.isZero then none else
      let k := d - m.dot c
      let (f, g) := (c + np.smul (k / np2), a - np.smul (m.dot a / np2))
      (span lo hi (sides.map fun (m', e) => (m'.dot f - e, m'.dot g))).map fun (l, h) =>
        (k * k / np2, -(2 * k * m.dot a / np2), m.dot a * m.dot a / np2, l, h)
  let axis := (span lo hi (sides.map fun (m, e) => (m.dot c - e, m.dot a))).toList.map fun (l, h) => slab l h
  let outer := turns.map fun (p, q, s, l, h) => piece p q s l h
  let inner := axis ++ (turns ++ cones).map fun (p, q, s, l, h) => slab l h \ piece p q s l h
  return unions outer ∩ unions inner

/-- `spin s c a` is the region swept by `s`, a union of convex polyhedra, in a full revolution about the line through
`c` in the direction `a`. -/
def spin : Solid → P3 → P3 → Res Solid
  | .union s t, c, a => do return (← spin s c a) ∪ (← spin t c a)
  | s, c, a => do
    let some sides := flatSides s | throw "a solid turned whole that is not of convex parts of flat sides"
    spinSides sides c a

/-!
### Partial revolutions

We cut a convex solid by the planes through the axis that contain the direction each face faces, perpendicular to the
axis. Each part then lies on one side of every such plane of its own faces, so going around each circle about the axis
enters each part at most once, through a face it faces away from, and leaves it at most once, through a face it faces.
As the part rotates from one of these planes to the next and further, its slice of a circle is an arc, which the
rotation lengthens by the angle rotated. So between the two planes, what lies ahead of where the circle enters is within
the faces it faces away from, and what lies behind where it leaves is within the faces it faces. From the later plane to
the earlier one rotated, the swept region is all of that part's full revolution.
-/

/-- `spansPlane l` holds when some three of the points in `l` are not on one line. -/
def spansPlane : List P3 → Bool
  | [] => false
  | p :: l => match l.find? (· != p) with
    | none => false
    | some q => l.any fun r => !((q - p).cross (r - p) == vec 0 0 0)

/-- `turnWay a l co si v` is the vector `v` rotated about `a` by the angle with cosine `co` and sine `si`, where `l` is
the length `|a|`. This is Rodrigues' rotation formula. -/
def turnWay (a : P3) (l co si : Surd) (v : P3) : P3 :=
  v.smul co + (a.cross v).smul (si / l) + a.smul ((1 - co) * a.dot v / a.dot a)

/-- `turn s c a start stop` is the region swept by `s`, a union of convex polyhedra, as it rotates right-handed about
the line through `c` in the direction `a`, from its position rotated by the angle `start` to its position rotated by the
angle `stop`, each given by its cosine and sine. Where the two angles coincide, it is a full revolution. A flat part,
such as a square, sweeps a solid as well. -/
def turn (s : Solid) (c a : P3) (start stop : Surd × Surd) : Res Solid := do
  let aa := a.dot a
  if aa.isZero then throw "a line with no way"
  let l ← rootOf "the length of a line turned about" aa
  for (co, si) in [start, stop] do
    if !(co * co + si * si - 1).isZero then throw "a turn whose cosine and sine are not of one"
  let rot := fun (co si : Surd) (v : P3) => turnWay a l co si v
  let placed := fun (s : Solid) (co si : Surd) =>
    s.placed (c - rot co si c) (rot co si (vec 1 0 0)) (rot co si (vec 0 1 0)) (rot co si (vec 0 0 1))
  let s ← placed s start.1 start.2
  let (co, si) := (stop.1 * start.1 + stop.2 * start.2, stop.2 * start.1 - stop.1 * start.2)
  if (co - 1).isZero && si.isZero then return ← spin s c a
  -- `ahead x y` holds when `y` is less than a half revolution on from `x`, going right-handed about `a`.
  let ahead := fun (x y : P3) => decide (((x.cross y).dot a).sign > 0)
  -- Half-spaces bounded by planes through the axis, from `p` onward and up to `q`, and the wedge from `p` round to `q`.
  let past := fun (p : P3) => (-(a.cross p), -(a.cross p).dot c)
  let before := fun (q : P3) => (a.cross q, (a.cross q).dot c)
  let wedge := fun (p q : P3) =>
    let side := fun ((n, d) : P3 × Surd) => prim [(.plane n d, false)] none
    if ((p.cross q).dot a).sign ≥ 0 then side (past p) ∩ side (before q) else side (past p) ∪ side (before q)
  -- Four quarter revolutions about the axis, and the planes through it of each face.
  let some d := [vec 1 0 0, vec 0 1 0, vec 0 0 1].map (a.cross ·) |>.find? (· != vec 0 0 0) | throw "a line with no way"
  let quarter := [d, a.cross d, -d, -(a.cross d)]
  let steps := (Iv.ofSurd si).lo
  let pieces := fun (sides : List (P3 × Surd)) =>
    let faces := sides.filterMap fun (n, _) => let m := a.cross (n.cross a); if m == vec 0 0 0 then none else some m
    (List.range 4).flatMap fun i =>
      let (p, q) := (quarter[i]!, quarter[(i + 1) % 4]!)
      let within := (faces ++ faces.map (-·)).filter fun r => ahead p r && ahead r q
      let rays := sortBy ahead within |>.foldl (fun acc r => if acc.any (fun x => x.cross r == vec 0 0 0) then acc else acc ++ [r]) []
      let rays := p :: rays ++ [q]
      (rays.zip rays.tail).flatMap fun (p, q) =>
        -- Where it rotates by less than a quarter revolution, each wedge is cut into wedges no wider than the rotation.
        -- Since the angle exceeds its sine and a quarter revolution is less than `2`, `2 / sin` of them suffice.
        let more := if co.sign > 0 && steps > 0 then (List.range ((2 / steps).ceil.toNat)).foldl
          (fun (acc : List P3) _ => match acc.getLast? with
            | some x => let y := rot co si x; if ahead y q && ahead x y then acc ++ [y] else acc
            | none => acc) [p] else [p]
        let rays := more ++ [q]
        rays.zip rays.tail
  let one := fun (sides : List (P3 × Surd)) => do
    -- A piece of a solid part that is only a face of it lies on another piece, which sweeps all it does, so it is left
    -- out. Every piece of a flat part is flat, and is kept where it spans a plane.
    let kept := if solidly (cornersOf sides) then solidly else spansPlane
    let parts ← (pieces sides).filterMapM fun (p, q) => do
      let piece := sides ++ [past p, before q]
      if !kept (cornersOf piece) then return none
      let whole ← spinSides piece c a
      let mid := p + q
      let facing := fun ((n, _) : P3 × Surd) => (((n.cross a).dot mid).sign : Int)
      let within := fun (l : List (P3 × Surd)) => l.map fun (n, d) => (Surf.plane n d, false)
      let into := prim (within (piece.filter (facing · ≤ (0 : Int)) ++ [before q])) none
      let outOf := prim (within (piece.filter (facing · ≥ (0 : Int)) ++ [past p])) none
      let p' := rot co si p
      let between := if (p' - q).isZero || ((q.cross p').dot a).isZero && (q.dot p').sign > 0 then [] else [whole ∩ wedge q p']
      return some (unions ([whole ∩ into] ++ between ++ [← placed (whole ∩ outOf) co si]))
    return unions parts
  let rec go : Solid → Res Solid
    | .union s t => do return (← go s) ∪ (← go t)
    | s => do
      let some sides := flatSides s | throw "a solid turned that is not of convex parts of flat sides"
      one sides
  go s

end LeanKernel.Solid
