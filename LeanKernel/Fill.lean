/-
The solid a body fills under any motion, drawn by its own faces and edges, and what is buried left out first.

At each moment a body touches what it fills along curves: on a face where that goes along itself, on an edge that stands
out where the way it goes lies between its two faces (an edge that is hollow draws nothing). Each such stretch goes from
one border of a face to another, or along an edge from where the one face goes along itself to where the other does, and
between two moments at which one begins, ends or comes to another border it draws one four-sided sheet. So two sheets that
go on into one another have one border, the same from both.

Most of them are within the solid, where the body is deeper at some other moment. That is asked of a net of places with how
far each is from the body's boundary at the least: a place held deeper than `n` holds the ball of that radius about it, so one
question does for a whole part of a sheet; and from a place that is not held so deep there is none for as long as it
takes to get there. That is asked first, and only of where a face or an edge touches what is filled at that moment: what is told
buried is so with room to spare, and only what is left is worked out.
-/
import LeanKernel.Carry
namespace LeanKernel.Net
open scoped FloatConst

/-! ### A map of space that keeps lines straight -/

structure Affine where
  o : Pt
  x : Pt
  y : Pt
  z : Pt
deriving Inhabited

namespace Affine
@[inline] def way (a : Affine) (d : Pt) : Pt := a.x.smul d.x + a.y.smul d.y + a.z.smul d.z
@[inline] def at_ (a : Affine) (p : Pt) : Pt := a.o + a.way p
/-- As one that is such a map, by four places. -/
def of (f : Pt → Pt) : Affine :=
  let o := f ⟨0, 0, 0⟩
  ⟨o, (f ⟨64, 0, 0⟩ - o).smul (1 / 64), (f ⟨0, 64, 0⟩ - o).smul (1 / 64), (f ⟨0, 0, 64⟩ - o).smul (1 / 64)⟩
end Affine

/-! ### A solid by its faces and edges -/

/-- A face: its sheet, whether it looks along that's normal, what is round it, and that as straight bits (six numbers each),
each with which of its edges' uses it is of and up to which knot; how far those are off the edges at the most. -/
structure Facet where
  skin : Skin
  out : Bool
  uses : Array Use
  loops : Array (Array (Float × Float))
  segs : FloatArray
  whose : Array (Nat × Nat)
  bulge : Float
  /-- what that is in -/
  box : Pt × Pt
deriving Inhabited

/-- The way out of a face. -/
def Facet.up (f : Facet) (u v : Float) : Pt := let n := (f.skin.normal u v).unit; if f.out then n else -n
/-- Whether some numbers are within what is round it, as straight bits. -/
def Facet.has (f : Facet) (u v : Float) : Bool := f.loops.foldl (fun (b : Bool) (l : Array (Float × Float)) => b != within l (u, v)) false

/-- Where a face is on its sheet, by the cells of a grid over all its loops go over: of each whether it is off the face, all on it, or
(then `2 +` its number among those) one that what is round the face passes: of those whether the middle is on the face, the straight
bits of the loops that come into it, and those of the edges in space near it. -/
structure FaceMap where
  u0 : Float
  u1 : Float
  v0 : Float
  v1 : Float
  nu : Nat
  nv : Nat
  state : Array Nat
  near : Array (Bool × Array ((Float × Float) × (Float × Float)) × Array Nat)
deriving Inhabited

/-- What a small part of a face tells of where it can be the nearest. -/
structure Fan where
  /-- the way out in its middle, how far from there it goes, and by how much that way changes over it -/
  n : Pt
  wide : Float
  lean : Float
  /-- how much it bends in, where it does the most -/
  hollow : Float
deriving Inhabited

structure Shell where
  pieces : Array Piece
  facets : Array Facet
  /-- of each edge the two faces at it, each with which of its uses that is; none of one that is no edge of a face -/
  sides : Array (Array (Nat × Nat))
  size : Float
  side : Pt → Float
  /-- the faces in small parts, each with its face, and then the edges by the knots they are up to -/
  bits : Array (Nat × Patch)
  maps : Array FaceMap
  fans : Array Fan
  rims : Array (Nat × Nat)
  tree : Boxes
  /-- how big the solid is itself: its sheets may go on far past it -/
  wide : Float

/-- A sheet by the same numbers as one net, or as a few side by side, that are as good as it: that is told sooner, and which way
it looks nearer. -/
def Skin.asNet (s : Skin) (size : Float) : Skin :=
  if !(s.form matches .spline) || s.jets.told.isSome then s else
    let l := nettedIn s.at_ (size * held * 1e-2)
    let told := l.filterMap fun ((a, b, c, d), (s : Skin)) => s.jets.told.map ((a, b, c, d), ·)
    if l.size == 1 then l[0]!.2 else if told.size < l.size || l.size > 64 then s else
      let jet := fun (u v : Float) =>
        let within := fun (x a b : Float) => (a == 0 || a ≤ x) && (b == 1 || x ≤ b)
        match told.find? fun ((a, b, c, d), _) => within u a b && within v c d with
        | some ((a, b, c, d), g) =>
          let j := g ((u - a) / (b - a)) ((v - c) / (d - c))
          (⟨j.p, j.u.smul (1 / (b - a)), j.v.smul (1 / (d - c))⟩ : Jet)
        | none => s.jet u v
      { at_ := fun u v => (jet u v).p, jets := { told := some jet } }

def facetOf (n : Net) (f : Face) : Facet := Id.run do
  let s := (n.skins[f.skin]!).asNet n.size
  let uses := f.loops.flatten
  let mut segs := FloatArray.empty; let mut whose : Array (Nat × Nat) := #[]; let mut bulge := 0.0
  let mut pts : Array Pt := #[]
  for i in [0:uses.size] do
    let l := n.pieces[uses[i]!.piece]!.knots
    pts := pts ++ l.map fun (k : Knot) => k.p
    for k in [1:l.size] do
      let a := l[k - 1]!; let b := l[k]!
      for p in #[a.p, b.p] do segs := ((segs.push p.x).push p.y).push p.z
      whose := whose.push (i, k)
      bulge := max bulge (cubic a b 0.5 - a.p.mix b.p 0.5).len
  return ⟨s, f.out, uses, f.loops.map (trail n.pieces), segs, whose, 2 * bulge + 1e-9 * n.size, (pts.foldl lower pts[0]!, pts.foldl upper pts[0]!)⟩

/-- A face's sheet in small parts, those that are on the face or may be, each with half of what it goes over by either number; and
where on its sheet the face is. -/
def Facet.bits (f : Facet) (fine : Float) : FaceMap × Array (Patch × Float × Float) := Id.run do
  let all := f.loops.flatten
  let in_ := fun (x : Float) => max 0.0 (min 1.0 x)
  let (u0, u1, v0, v1) := all.foldl (init := ((1.0, 0.0, 1.0, 0.0) : Float × Float × Float × Float)) fun (a, b, c, d) (u, v) =>
    (min a u, max b u, min c v, max d v)
  let (u0, u1, v0, v1) := (in_ (u0 - 1e-6), in_ (u1 + 1e-6), in_ (v0 - 1e-6), in_ (v1 + 1e-6))
  let s : Skin := ⟨fun (u v : Float) => f.skin.at_ (u0 + (u1 - u0) * u) (v0 + (v1 - v0) * v), .spline⟩
  let g := s.grid fine
  let du := 0.5 * (u1 - u0) / g.nu.real; let dv := 0.5 * (v1 - v0) / g.nv.real
  let bits := f.loops.flatMap fun (l : Array (Float × Float)) => (Array.range l.size).map fun (i : Nat) => (l[i]!, l[(i + 1) % l.size]!)
  let mut out : Array (Patch × Float × Float) := #[]
  let mut state := Array.replicate (g.nu * g.nv) 0; let mut near := #[]
  for c in g.cells do
    let u := u0 + (u1 - u0) * c.u; let v := v0 + (v1 - v0) * c.v
    let into := bits.filter fun (((a, b), (x, y)) : (Float × Float) × (Float × Float)) =>
      let hu := 1.1 * du; let hv := 1.1 * dv
      min a x ≤ u + hu && max a x ≥ u - hu && min b y ≤ v + hv && max b y ≥ v - hv &&
        -- (Nor is all of it to one side of that bit.)
        ((x - a) * (v - b) - (y - b) * (u - a)).abs ≤ (x - a).abs * hv + (y - b).abs * hu
    let k := (c.u * g.nu.real).floor.toUInt64.toNat * g.nv + (c.v * g.nv.real).floor.toUInt64.toNat
    let has := f.has u v
    if !into.isEmpty then
      let pad : Pt := let r := f.bulge + 0.1 * (c.hi - c.lo).len; ⟨r, r, r⟩
      let close := (Array.range f.whose.size).filter fun (i : Nat) => let at_ := fun (k : Nat) => f.segs.get! (6 * i + k)
        meets (lower ⟨at_ 0, at_ 1, at_ 2⟩ ⟨at_ 3, at_ 4, at_ 5⟩) (upper ⟨at_ 0, at_ 1, at_ 2⟩ ⟨at_ 3, at_ 4, at_ 5⟩) (c.lo - pad) (c.hi + pad)
      state := state.set! k (2 + near.size); near := near.push (has, into, close)
    else if has then state := state.set! k 1
    if !into.isEmpty || has then out := out.push ({ c with u, v }, du, dv)
  return (⟨u0, u1, v0, v1, g.nu, g.nv, state, near⟩, out)

/-- An edge whose places have their numbers on each of its sheets: it is found as where two cross, and may lie on more. -/
def Piece.everywhere (q : Piece) (skins : Array Skin) : Piece :=
  let on := fun (a b : Knot) (t : Float) => (q.on a b t).map fun (k : Knot) =>
    if k.par.size ≥ 2 * q.owners.size then k else
      let near := fun (j : Nat) => a.par[j]! + (b.par[j]! - a.par[j]!) * t
      { k with par := (Array.range q.owners.size).flatMap fun (i : Nat) =>
        let (u, v) := (skins[q.owners[i]!]!).foot k.p (near (2 * i)) (near (2 * i + 1))
        #[u, v] }
  { q with on }

/-- How much a face bends in at a place, along the way it does the most: by how the way out of it leans against the way gone. -/
def Facet.hollow (f : Facet) (u v : Float) : Float :=
  if f.skin.form matches .plane .. then 0 else
  let h := 1e-4
  let a := (f.skin.at_ (u + h) v - f.skin.at_ (u - h) v); let b := (f.skin.at_ u (v + h) - f.skin.at_ u (v - h))
  let m := f.up (u + h) v - f.up (u - h) v; let n := f.up u (v + h) - f.up u (v - h)
  -- (The least `x` for which the two forms have `l - x e` nothing along some way.)
  let e := a.dot a; let g := a.dot b; let k := b.dot b
  let l := m.dot a; let o := 0.5 * (m.dot b + n.dot a); let q := n.dot b
  let det := e * k - g * g
  if !(det > 1e-12 * e * k) then 0 else
    let mid := 0.5 * (l * k + q * e - 2 * o * g) / det; let all := (l * q - o * o) / det
    max 0 ((max 0 (mid * mid - all)).sqrt - mid)

/-- A solid by what bounds it, as it is cut up and its faces found. -/
def Shell.of (n : Net) (side : Pt → Float) : Except String Shell := do
  let n := { n with pieces := n.pieces.map fun (q : Piece) => q.everywhere n.skins }
  let facets := (n.faces.map fun (f : Face) => Task.spawn fun _ => facetOf n f).map Task.get
  let ends := facets.map fun (f : Facet) => f.box
  let wide := (ends.foldl (fun (m : Pt) (b : Pt × Pt) => upper m b.2) ends[0]!.2 - ends.foldl (fun (m : Pt) (b : Pt × Pt) => lower m b.1) ends[0]!.1).len / 1.7320508
  let mut sides : Array (Array (Nat × Nat)) := Array.replicate n.pieces.size #[]
  for i in [0:facets.size] do
    let l := facets[i]!.uses
    for k in [0:l.size] do sides := sides.modify l[k]!.piece (·.push (i, k))
  for i in [0:sides.size] do
    if sides[i]!.size != 0 && sides[i]!.size != 2 then
      let p := n.pieces[i]!
      throw s!"an edge of {sides[i]!.size} faces, about {repr (p.knots[p.knots.size / 2]!).p}"
  let size := n.size
  let bits := (facets.mapIdx fun (i : Nat) (f : Facet) => Task.spawn fun _ =>
    let (map, bits) := f.bits (wide / 96)
    (map, bits.map fun ((c, du, dv) : Patch × Float × Float) =>
      let n := f.up c.u c.v
      let (wide, fan, hollow) := (#[(1, 0), (1, 1), (0, 1), (-1, 1), (-1, 0), (-1, -1), (0, -1), (1, -1)] : Array (Float × Float)).foldl
        (init := (0.0, 0.0, f.hollow c.u c.v)) fun ((l, m, k) : Float × Float × Float) (x, y) =>
          let (u, v) := (max 0 (min 1 (c.u + x * du)), max 0 (min 1 (c.v + y * dv)))
          (max l (f.skin.at_ u v - c.p).len, max m (f.up u v - n).len, if x == 0 || y == 0 then k else max k (f.hollow u v))
      -- (Somewhat more than it is at those.)
      ((i, c), (⟨n, 1.1 * wide + 1e-9 * size, 1.3 * fan + 1e-6, 1.1 * hollow⟩ : Fan)))).map Task.get
  let maps := bits.map (·.1); let bits := bits.flatMap (·.2)
  let (bits, fans) := (bits.map (·.1), bits.map (·.2))
  let rims := (Array.range n.pieces.size).flatMap fun (i : Nat) => if sides[i]!.isEmpty then #[] else
    (Array.range (n.pieces[i]!.knots.size - 1)).map fun (k : Nat) => (i, k + 1)
  let boxes := (bits.map fun ((_, c) : Nat × Patch) => (c.lo, c.hi)) ++ rims.map fun ((i, k) : Nat × Nat) =>
    let l := n.pieces[i]!.knots; let a := l[k - 1]!; let b := l[k]!
    let r := (cubic a b 0.5 - a.p.mix b.p 0.5).len * 2 + 1e-9 * n.size; let g : Pt := ⟨r, r, r⟩
    (lower a.p b.p - g, upper a.p b.p + g)
  return ⟨n.pieces, facets, sides, n.size, side, bits, maps, fans, rims, .of boxes, wide⟩

/-- How far a place is from one of those parts at the least: it is in its box, and in a layer along its own plane. -/
def Shell.bound (s : Shell) (p : Pt) (i : Nat) : Float :=
  if i < s.bits.size then
    let c := s.bits[i]!.2
    let h := (p - c.p).dot c.n
    max (offBox c.lo c.hi p) (max (h - c.high) (c.low - h))
  else
    let (j, k) := s.rims[i - s.bits.size]!
    let l := s.pieces[j]!.knots; let a := l[k - 1]!.p; let w := l[k]!.p - a
    let t := max 0 (min 1 ((p - a).dot w / (w.dot w + 1e-300)))
    max 0 ((p - (a + w.smul t)).len - 2 * (cubic l[k - 1]! l[k]! 0.5 - a - w.smul 0.5).len - 1e-9 * s.size)

/-! ### How far the nearest is, and on which side of it -/

/-- The nearest of some boxes' things, how far that is with what else it tells: each asked for what is nearer than so much. -/
def nearestOf {α : Type} (p : Pt) (far : Nat → Float → Option (Float × α)) : Boxes → Float × α → Float × α
  | .few l, best => l.foldl (fun (b : Float × α) (x : Nat × Pt × Pt) => if offBox x.2.1 x.2.2 p ≥ b.1 then b else (far x.1 b.1).getD b) best
  | .halves lo hi a b, best => if offBox lo hi p ≥ best.1 then best else
      if Boxes.off p a ≤ Boxes.off p b then nearestOf p far b (nearestOf p far a best) else nearestOf p far a (nearestOf p far b best)

/-- Which of some straight bits is nearest a place, and the square of how far: of `left` more from the `i`th on. -/
def nearSeg (l : FloatArray) (p : Pt) : Nat → Nat → Float → Nat → Float × Nat
  | 0, _, d, best => (d, best)
  | left + 1, i, d, best =>
    let j := 6 * i
    let ax := l.get! j; let ay := l.get! (j + 1); let az := l.get! (j + 2)
    let wx := l.get! (j + 3) - ax; let wy := l.get! (j + 4) - ay; let wz := l.get! (j + 5) - az
    let x := p.x - ax; let y := p.y - ay; let z := p.z - az
    let t := max 0 (min 1 ((x * wx + y * wy + z * wz) / (wx * wx + wy * wy + wz * wz + 1e-300)))
    let x := x - wx * t; let y := y - wy * t; let z := z - wz * t
    let e := x * x + y * y + z * z
    if e < d then nearSeg l p left (i + 1) e i else nearSeg l p left (i + 1) d best

/-- The place of an edge nearest another, between its knot `k` and the one before, with how far on it is. (Near by on the
edge itself, else on the cubic between them.) -/
def Piece.footOn (q : Piece) (k : Nat) (p : Pt) (size : Float) : Knot × Float := Id.run do
  let a := q.knots[k - 1]!; let b := q.knots[k]!
  let long := (b.p - a.p).len + 1e-300
  let in_ := fun (t : Float) => max 0.0 (min 1.0 t)
  let mut t := in_ ((p - a.p).dot (b.p - a.p) / (long * long))
  for _ in [0:6] do
    let h := 1e-4
    let w := (cubic a b (t + h) - cubic a b (t - h)).smul (0.5 / h)
    t := in_ (t + (p - cubic a b t).dot w / (w.dot w + 1e-300))
  let mut x : Knot := ⟨cubic a b t, (a.way.mix b.way t).unit, (Array.range a.par.size).map fun (i : Nat) => a.par[i]! + (b.par[i]! - a.par[i]!) * t⟩
  if (p - x.p).len > 1e-3 * size then return (x, t)
  for _ in [0:4] do
    match q.on a b t with
    | none => break
    | some y =>
      x := y
      let next := in_ (t + (p - y.p).dot y.way / long)
      if (next - t).abs < 1e-12 then break
      t := next
  return (x, t)

/-- Whether a place of a face's sheet is on the face: by the cell of it that it is in, and if what is round the face passes that, by
the straight bits round it near it, and near those by the edge itself; else by how many of them are between it and the middle. -/
def Shell.holds (s : Shell) (k : Nat) (p : Pt) (u v : Float) : Bool :=
  let f := s.facets[k]!; let m := s.maps[k]!
  let x := (u - m.u0) / (m.u1 - m.u0); let y := (v - m.v0) / (m.v1 - m.v0)
  if !(x ≥ 0 && x ≤ 1 && y ≥ 0 && y ≤ 1) then false else
  let i := min (m.nu - 1) (x * m.nu.real).floor.toUInt64.toNat; let j := min (m.nv - 1) (y * m.nv.real).floor.toUInt64.toNat
  match m.state[i * m.nv + j]! with
  | 0 => false
  | 1 => true
  | t =>
    let (mid, into, close) := m.near[t - 2]!
    let off := fun (i : Nat) => let at_ := fun (k : Nat) => f.segs.get! (6 * i + k)
      let a : Pt := ⟨at_ 0, at_ 1, at_ 2⟩; let w : Pt := ⟨at_ 3, at_ 4, at_ 5⟩ - a
      (p - a - w.smul (max 0 (min 1 ((p - a).dot w / (w.dot w + 1e-300))))).len
    let (d, n) := close.foldl (init := (1e300, 0)) fun (b : Float × Nat) (i : Nat) => let d := off i; if d < b.1 then (d, i) else b
    if d ≤ f.bulge then
      let (j, k) := f.whose[n]!
      let e := f.uses[j]!; let q := s.pieces[e.piece]!
      let (x, t) := q.footOn k p s.size
      if (k = 1 && t ≤ 0) || (k + 1 = q.knots.size && t ≥ 1) then f.has u v else
        let n := f.up x.par[2 * e.slot]! x.par[2 * e.slot + 1]!
        (p - x.p).dot (n.cross (if e.fwd then x.way else -x.way)) ≥ 0
    else
      -- (From it to the middle, how many it crosses.)
      let c : Float × Float := (m.u0 + (m.u1 - m.u0) * (i.real + 0.5) / m.nu.real, m.v0 + (m.v1 - m.v0) * (j.real + 0.5) / m.nv.real)
      let turn := fun (p q r : Float × Float) => (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)
      into.foldl (init := mid) fun (in_ : Bool) ((a, b) : (Float × Float) × (Float × Float)) =>
        if turn a b (u, v) * turn a b c < 0 && turn (u, v) c a * turn (u, v) c b < 0 then !in_ else in_

/-- How far a place is from a solid's boundary, below zero within, by the nearest place there is, of a face or an edge; and the way
that grows the fastest, which is by as much as one goes. -/
def Shell.offs (s : Shell) (p : Pt) (near : Nat × Float × Float := (0, -1, -1)) : Float × Pt × (Nat × Float × Float) :=
  let far : Nat → Float → Option (Float × (Unit → Float × Pt) × (Nat × Float × Float)) := fun (i : Nat) (best : Float) =>
    if s.bound p i ≥ best then none else
      if i < s.bits.size then
        let fan := s.fans[i]!; let (j, c) := s.bits[i]!; let f := s.facets[j]!
        -- (What it is square over is no further to the side of its middle than it goes, and than the way out leans over so far.)
        let w := p - c.p; let h := w.dot fan.n; let side := fan.wide + best * fan.lean
        if w.dot w - h * h > side * side || (f.skin.form.under p).any fun q => (q - p).len ≥ best then none else
          let (u, v) := if i == near.1 && near.2.1 ≥ 0 then f.skin.under p near.2.1 near.2.2 else f.skin.under p c.u c.v
          let q := f.skin.at_ u v
          let d := (q - p).len
          -- (Only where it is square over it: past a border of the sheet the nearest is an edge's, that tells the side there.)
          if !(d < best) then none else
            let n := f.up u v
            if ((p - q).cross n).len ≤ 1e-6 * d + 1e-9 * s.size && s.holds j q u v then
              some (d, fun (_ : Unit) => (if (p - q).dot n < 0 then -d else d, n), (i, u, v)) else none
      else
        let (j, k) := s.rims[i - s.bits.size]!
        let q := s.pieces[j]!; let (x, t) := q.footOn k p s.size; let d := (x.p - p).len
        if !(d < best) then none else some (d, (fun (_ : Unit) =>
          let l := s.sides[j]!
          -- (At a corner more than two faces meet.)
          let from_ := (p - x.p).smul (1 / (d + 1e-300)); let told := fun (within : Bool) => if within then (-d, -from_) else (d, from_)
          if (k = 1 && t ≤ 0) || (k + 1 = q.knots.size && t ≥ 1) || l.size != 2 then told (s.side p < 0) else
            let up := fun ((a, b) : Nat × Nat) => let f := s.facets[a]!; let e := f.uses[b]!
              (f.up x.par[2 * e.slot]! x.par[2 * e.slot + 1]!, if e.fwd then x.way else -x.way)
            let (n, w) := up l[0]!; let (m, _) := up l[1]!
            let g := (p - x.p).dot n; let h := (p - x.p).dot m
            -- (Out of one that stands out is past either face, of a hollow one past both.)
            told ((if (n.cross m).dot w > 0 then max g h else min g h) < 0)), (i, 0, 0))
  -- (First by the part that was the nearest from somewhere near: that is near again.)
  let none_ : Float × (Unit → Float × Pt) × (Nat × Float × Float) := (1e300, fun _ => (1e300, ⟨0, 0, 0⟩), (0, -1, -1))
  let first := if near.2.1 < 0 then none_ else (far near.1 1e300).getD none_
  let (_, up, at_) := nearestOf p (fun i best => if i == near.1 && near.2.1 ≥ 0 then none else far i best) s.tree first
  let (d, n) := up (); (d, n, at_)
def Shell.off (s : Shell) (p : Pt) : Float := (s.offs p).1

/-- How much its faces bend in, where they do the most no further than so far from a place. -/
def Shell.hollow (s : Shell) (p : Pt) (far : Float) : Float := go s.tree 0
where go : Boxes → Float → Float
  | .few l, m => l.foldl (fun (m : Float) (i, lo, hi) => if i < s.bits.size && offBox lo hi p ≤ far then max m (s.fans[i]!).hollow else m) m
  | .halves lo hi a b, m => if offBox lo hi p > far then m else go b (go a m)

/-! ### The net that stands for it -/

/-- Places over a body at even steps, each with how far it is from the body's boundary at the least, below zero within. -/
structure Depths where
  lo : Pt
  hi : Pt
  h : Float
  nx : Nat
  ny : Nat
  nz : Nat
  far : FloatArray
deriving Inhabited

/-- Of the eight places about one the most any tells of it: about each there is none of the boundary as far as it says. -/
def Depths.most (f : Depths) (i : Nat) (u v w : Float) : Nat → Float → Float
  | 0, best => best
  | k + 1, best =>
    let a := k / 4; let b := k / 2 % 2; let c := k % 2
    let x := u - a.real; let y := v - b.real; let z := w - c.real
    let d := f.far.get! (i + (a * f.ny + b) * f.nz + c)
    let more := d.abs - f.h * (x * x + y * y + z * z).sqrt
    f.most i u v w k (if more > best.abs then (if d < 0 then -more else more) else best)

/-- How far a place is from the boundary at the least, below zero within; nothing where that is not told. -/
def Depths.at_ (f : Depths) (x y z : Float) : Float :=
  let a := max (max (f.lo.x - x) (x - f.hi.x)) 0; let b := max (max (f.lo.y - y) (y - f.hi.y)) 0; let c := max (max (f.lo.z - z) (z - f.hi.z)) 0
  if a + b + c > 0 then (a * a + b * b + c * c).sqrt else
    let u := (x - f.lo.x) / f.h; let v := (y - f.lo.y) / f.h; let w := (z - f.lo.z) / f.h
    let i := min (f.nx - 2) u.floor.toUInt64.toNat; let j := min (f.ny - 2) v.floor.toUInt64.toNat; let k := min (f.nz - 2) w.floor.toUInt64.toNat
    f.most ((i * f.ny + j) * f.nz + k) (u - i.real) (v - j.real) (w - k.real) 8 0

/-- With places so far apart. Where another such net tells of much more than that already, it is as that says. -/
def Shell.depths (s : Shell) (h : Float) (rough : Option Depths) : Depths :=
  let l := s.bits.map fun ((_, c) : Nat × Patch) => c
  let tree := Boxes.of (l.map fun (c : Patch) => (c.lo, c.hi))
  let g : Pt := ⟨2.137 * h, 2.251 * h, 2.193 * h⟩
  let lo := l.foldl (fun (m : Pt) (c : Patch) => lower m c.lo) l[0]!.lo - g
  let hi := l.foldl (fun (m : Pt) (c : Patch) => upper m c.hi) l[0]!.hi + g
  let many := fun (x : Float) => (x / h).ceil.toUInt64.toNat + 1
  let nx := many (hi.x - lo.x); let ny := many (hi.y - lo.y); let nz := many (hi.z - lo.z)
  let rows := (Array.range nx).map fun (i : Nat) => Task.spawn fun _ => Id.run do
    let mut out : Array Float := #[]
    for j in [0:ny] do
      let mut was := 0.0; let mut in_ := false
      for k in [0:nz] do
        let p : Pt := lo + ⟨i.real * h, j.real * h, k.real * h⟩
        let known := match rough with | some f => f.at_ p.x p.y p.z | none => 0
        if known.abs > 3 * h then
          was := known.abs; in_ := known < 0
        else
          let d := Boxes.nearest p (s.bound p) tree 1e300
          -- (On one side with the place before it, if no part of the boundary can lie between the two.)
          if was + d ≤ h then in_ := s.side p < 0
          was := d
        out := out.push (if in_ then -was else was)
    return out
  ⟨lo, lo + ⟨(nx - 1).real * h, (ny - 1).real * h, (nz - 1).real * h⟩, h, nx, ny, nz, ⟨rows.flatMap Task.get⟩⟩

/-! ### What is filled -/

/-- A body with its motion, all worked out beforehand that is asked for again and again. -/
structure Filling where
  shell : Shell
  depths : Depths
  motion : Motion
  /-- the moments, evenly from 0 to 1, with twelve numbers each: the map from space back into the body -/
  n : Nat
  back : FloatArray
  /-- how far any place of the body goes from one of them to the next, at the most -/
  step : Float
  /-- how much the way of a place by the body bends, as the body sees it, at the most -/
  bend : Float
  /-- how the body's places go, in its own directions: that at the origin, and what is more 64 along each way -/
  flow : Array Table
  /-- at each of the moments where they are, and how they go -/
  at_ : Array Affine
  goes_ : Array Affine

def flowAt (flow : Array Table) (t : Float) : Affine :=
  ⟨flow[0]!.at_ t, (flow[1]!.at_ t).smul (1 / 64), (flow[2]!.at_ t).smul (1 / 64), (flow[3]!.at_ t).smul (1 / 64)⟩

def Motion.filling (m : Motion) (shell : Shell) : Except String Filling := do
  let depths := shell.depths (shell.wide / 96) (some (shell.depths (shell.wide / 32) none))
  let (lo, hi) := (depths.lo, depths.hi)
  let corners := #[lo.x, hi.x].flatMap fun (x : Float) => #[lo.y, hi.y].flatMap fun (y : Float) => #[lo.z, hi.z].map fun (z : Float) => (⟨x, y, z⟩ : Pt)
  let moments : Array Float := #[0.0, 0.137, 0.5, 0.829, 1.0]
  if !(moments.all fun (t : Float) => let f := Affine.of (m.move t); corners.all fun (p : Pt) => (f.at_ p - m.move t p).len < 1e-9 * shell.size) then
    throw "a motion that bends the body"
  let rate := 1.02 * ((Array.range 65).flatMap fun (i : Nat) => corners.map fun (p : Pt) => (m.way (i.real / 64) p).len).foldl max 1e-300
  let n := 1024
  let back := (Array.range (n + 1)).foldl (init := FloatArray.empty) fun (l : FloatArray) (i : Nat) =>
    let f := Affine.of (m.back (i.real / n.real))
    (#[f.o, f.x, f.y, f.z] : Array Pt).foldl (fun (l : FloatArray) (p : Pt) => ((l.push p.x).push p.y).push p.z) l
  let flow := tabledAll (fun (t : Float) =>
    let o := m.own t ⟨0, 0, 0⟩
    #[o, m.own t ⟨64, 0, 0⟩ - o, m.own t ⟨0, 64, 0⟩ - o, m.own t ⟨0, 0, 64⟩ - o]) (Array.replicate 4 (rate * 1e-11))
  let moments := (Array.range (n + 1)).map fun (i : Nat) => i.real / n.real
  let at_ := moments.map fun (t : Float) => Affine.of (m.move t)
  -- (By what the maps back at three moments one after another tell of where the body's corners are at the middle one.)
  let seen := fun (i : Nat) (p : Pt) => let g := fun (k : Nat) => back.get! (12 * i + k)
    ((⟨g 0, g 1, g 2⟩ : Pt) + (⟨g 3, g 4, g 5⟩ : Pt).smul p.x + (⟨g 6, g 7, g 8⟩ : Pt).smul p.y + (⟨g 9, g 10, g 11⟩ : Pt).smul p.z)
  let bend := 1.05 * n.real * n.real * (Array.range (n - 1)).foldl (init := 0.0) fun (l : Float) (i : Nat) =>
    corners.foldl (init := l) fun (l : Float) (c : Pt) => let p := at_[i + 1]!.at_ c
      max l (seen (i + 2) p + seen i p - (seen (i + 1) p).smul 2).len
  return ⟨shell, depths, m, n, back, rate / n.real, bend, flow, at_, moments.map fun (t : Float) => flowAt flow t⟩

namespace Filling

/-- How its places go at a moment, as it sees them. -/
def goes (w : Filling) (t : Float) : Affine := flowAt w.flow t

/-- How far a place is from the body at one of the moments, at the least. -/
def rough (w : Filling) (p : Pt) (i : Nat) : Float :=
  let l := w.back; let j := 12 * i
  w.depths.at_ (l.get! j + l.get! (j + 3) * p.x + l.get! (j + 6) * p.y + l.get! (j + 9) * p.z)
    (l.get! (j + 1) + l.get! (j + 4) * p.x + l.get! (j + 7) * p.y + l.get! (j + 10) * p.z)
    (l.get! (j + 2) + l.get! (j + 5) * p.x + l.get! (j + 8) * p.y + l.get! (j + 11) * p.z)

/-- Whether the body holds a place deeper than `deep` at one of the moments from the `i`th on: none is, till it can have gone
from as deep as it is to that. -/
def holdsFrom (w : Filling) (p : Pt) (deep : Float) : Nat → Nat → Bool
  | 0, _ => false
  | left + 1, i => if i > w.n then false else
    let d := w.rough p i
    if d ≤ -deep then true else w.holdsFrom p deep left (i + max 1 ((d + deep) / w.step).floor.toUInt64.toNat)
/-- Whether a ball in space is all within what is filled, for sure. -/
def holds (w : Filling) (p : Pt) (r : Float) : Bool := w.holdsFrom p (r + 1e-6 * w.shell.size) (w.n + 1) 0

/-- The first moment from the `i`th on about which the body may come to a place; past the last, if it never does. -/
def doubt (w : Filling) (p : Pt) : Nat → Nat → Nat
  | 0, i => i
  | left + 1, i => if i > w.n then i else
    let d := w.rough p i
    if d ≤ 0.51 * w.step then i else w.doubt p left (i + max 1 (d / w.step - 0.51).ceil.toUInt64.toNat)

/-- How far a place is from the body at a moment, how fast that grows, and how fast the place goes by it. -/
def offAt (w : Filling) (p : Pt) (t : Float) (near : Nat × Float × Float := (0, -1, -1)) : Float × Float × Float × Nat × Float × Float :=
  let q := w.motion.back t p; let (d, n, near) := w.shell.offs q near; let v := (w.goes t).at_ q
  (d, -(n.dot v), v.len, near)

/-- What goes as a cubic from 0 to 1, by what it is at both and how fast it goes there: where the lowest is between, and how low. -/
def dipOf (x g y h : Float) : Float × Float :=
  let k := 3 * (y - x) - 2 * g - h; let l := g + h - 2 * (y - x)
  let s := -g / (k + (k * k - 3 * g * l).sqrt); let z := x + s * (g + s * (k + s * l))
  if s > 0 && s < 1 && z < min x y then (s, z) else if x < y then (0, x) else (1, y)

/-- The least of that from one moment to another, or some of it below zero, by what it is at both. How far a place is from any one
face, edge or corner, also one that is the nearest only somewhere between, bends down by no more than the place's way does, and the
most hollow face near by how fast it goes: with so much of `(t - a) (t - b)` added it bends up, is the same at both, and is no
less between. So it is above its tangents there, and no lower than where they meet. Where that does not tell, it is as low as the cubics
from each to one between them, if that is more than how far the one from end to end is off there (which it is by sixteen times more
than they are). Else each half is asked: something else comes nearer in one. -/
def lowest (w : Filling) (p : Pt) : Nat → Float → Float × Float × Float × Nat × Float × Float → Float → Float × Float × Float × Nat × Float × Float → Float
  | 0, _, (x, _), _, (y, _) => min x y
  | more + 1, a, (x, g, v, near), b, (y, h, u, _) =>
    let d := b - a; let fast := max u v + w.bend * d
    if x < 0 || y < 0 || x + y > fast * d || d < 1e-13 then min x y else
    let bend := w.bend + w.shell.hollow (w.motion.back a p) (min x y + 2 * fast * d) * fast * fast
    let g' := g - bend * d / 2; let h' := h + bend * d / 2
    let other := min (y - (x + g' * d)) (x - (y - h' * d)) < -1e-15 * w.shell.size
    if !other && (g' ≥ 0 || h' ≤ 0 || x + g' * (y - x - h' * d) / (g' - h') > 0) then min x y else
    let s := max 0.25 (min 0.75 (dipOf x (g * d) y (h * d)).1); let m := a + s * d; let z := w.offAt p m near
    if z.1 < 0 then z.1 else
    let k := 3 * (y - x) - (2 * g + h) * d; let l := (g + h) * d - 2 * (y - x)
    let miss := (z.1 - (x + s * (g * d + s * (k + s * l)))).abs + (z.2.1 * d - (g * d + s * (2 * k + s * 3 * l))).abs
    let low := min (dipOf x (g * s * d) z.1 (z.2.1 * s * d)).2 (dipOf z.1 (z.2.1 * (1 - s) * d) y (h * (1 - s) * d)).2
    if low.abs > miss then low else
      let first := lowest w p more a (x, g, v, near) m z
      if first < 0 then first else min first (lowest w p more m z b (y, h, u, near))

/-- Below zero where the body is at some moment. -/
def side (w : Filling) (p : Pt) : Float := Id.run do
  -- The stretches of moments about which it may be there, and where in each it is the deepest there by the net.
  let mut i := 0; let mut spans : Array (Float × Nat × Nat × Nat) := #[]
  for _ in [0:w.n + 1] do
    i := w.doubt p (w.n + 1) i
    if i > w.n then break
    let mut j := i; let mut least := (1e300, i)
    for _ in [0:w.n] do
      let d := w.rough p j
      if d < 0 then return d
      if d < least.1 then least := (d, j)
      if j < w.n && w.rough p (j + 1) ≤ 0.51 * w.step then j := j + 1 else break
    spans := spans.push (least.1, least.2, i, j)
    i := j + 1
  -- By how far it truly is: first at those, and then from one moment to the next, or to when it can have come there from so far.
  spans := spans.qsort (·.1 < ·.1); let n := w.n.real
  for (_, k, _) in spans do
    let d := (w.offAt p (k.real / n)).1
    if d < 0 then return d
  for (_, _, first, last) in spans do
    let mut a := max 0 ((first.real - 0.51) / n); let b := min 1 ((last.real + 0.51) / n)
    let mut x := w.offAt p a
    for _ in [0:last - first + 2] do
      if x.1 < 0 then return x.1
      if a ≥ b then break
      let next := min b (a + max (1.02 / n) (0.9 * x.1 / (x.2.2.1 + 1e-300))); let y := w.offAt p next x.2.2.2
      let d := w.lowest p 60 a x next y
      if d < 0 then return d
      a := next; x := y
  -- (How far off is not told.)
  return 1e-9 * w.shell.size

end Filling

/-! ### What is buried, before any of it is worked out -/

/-- A place of a solid's boundary with the ways out of it there: of an edge its two faces', of a face its own twice. -/
structure Spot where
  p : Pt
  n : Pt
  m : Pt
deriving Inhabited
def Spot.mid (a b : Spot) : Spot := ⟨a.p.mix b.p 0.5, a.n.mix b.n 0.5, a.m.mix b.m 0.5⟩

/-- A small part of it between four places, of an edge between two, each twice. -/
structure Quad where
  a : Spot
  b : Spot
  c : Spot
  d : Spot
deriving Inhabited

namespace Filling

/-- Whether a small part of the body's boundary may draw something, from one of the moments to another, that is not buried. It
draws only where one way out of it goes forward and one back, there or between there and the next: if all go the one way, by
more than a quarter of what they change by, none does. And none of what is in a ball that is filled is bare. Else each half of it
is asked, across the way it is the longest in space, till it is small. -/
def opens (w : Filling) : Nat → Quad → Nat → Nat → Bool
  | 0, _, _, _ => true
  | deep + 1, q, i, j =>
    let f := w.goes_[i]!; let g := w.goes_[j]!
    let least := fun (x y z u : Float) => min (min x y) (min z u); let most := fun (x y z u : Float) => max (max x y) (max z u)
    let a := f.at_ q.a.p; let b := f.at_ q.b.p; let c := f.at_ q.c.p; let d := f.at_ q.d.p
    let a' := g.at_ q.a.p; let b' := g.at_ q.b.p; let c' := g.at_ q.c.p; let d' := g.at_ q.d.p
    let nlo := min (least (q.a.n.dot a) (q.b.n.dot b) (q.c.n.dot c) (q.d.n.dot d)) (least (q.a.n.dot a') (q.b.n.dot b') (q.c.n.dot c') (q.d.n.dot d'))
    let nhi := max (most (q.a.n.dot a) (q.b.n.dot b) (q.c.n.dot c) (q.d.n.dot d)) (most (q.a.n.dot a') (q.b.n.dot b') (q.c.n.dot c') (q.d.n.dot d'))
    let mlo := min (least (q.a.m.dot a) (q.b.m.dot b) (q.c.m.dot c) (q.d.m.dot d)) (least (q.a.m.dot a') (q.b.m.dot b') (q.c.m.dot c') (q.d.m.dot d'))
    let mhi := max (most (q.a.m.dot a) (q.b.m.dot b) (q.c.m.dot c) (q.d.m.dot d)) (most (q.a.m.dot a') (q.b.m.dot b') (q.c.m.dot c') (q.d.m.dot d'))
    let more := 0.25 * max (nhi - nlo) (mhi - mlo)
    if min nlo mlo > more || max nhi mhi < -more then false else
      let f := w.at_[i]!; let g := w.at_[j]!
      let a := f.at_ q.a.p; let b := f.at_ q.b.p; let c := f.at_ q.c.p; let d := f.at_ q.d.p
      let a' := g.at_ q.a.p; let b' := g.at_ q.b.p; let c' := g.at_ q.c.p; let d' := g.at_ q.d.p
      let o := (a + b + c + d + a' + b' + c' + d').smul 0.125
      let r := 1.15 * max (most (a - o).len (b - o).len (c - o).len (d - o).len) (most (a' - o).len (b' - o).len (c' - o).len (d' - o).len)
      if w.holds o r then false else if r < w.shell.wide / 256 then true else
        let u := max (a - b).len (c - d).len; let v := max (a - c).len (b - d).len
        let t := most (a - a').len (b - b').len (c - c').len (d - d').len
        let long := max u v
        if j > i + 1 && t ≥ long then let m := (i + j) / 2; opens w deep q i m || opens w deep q m j
        else if long < 0.3 * t then true
        else if u ≥ v then
          let x := q.a.mid q.b; let y := q.c.mid q.d
          opens w deep ⟨q.a, x, q.c, y⟩ i j || opens w deep ⟨x, q.b, y, q.d⟩ i j
        else
          let x := q.a.mid q.c; let y := q.b.mid q.d
          opens w deep ⟨q.a, q.b, x, y⟩ i j || opens w deep ⟨x, y, q.c, q.d⟩ i j

/-- Of some such parts together, in which of 128 even steps of the time any may. -/
def openAt (w : Filling) (l : Array Quad) : Array Bool :=
  (Array.range 128).map fun (i : Nat) => l.any fun (q : Quad) => w.opens 24 q (w.n / 128 * i) (w.n / 128 * (i + 1))

end Filling

/-- A face in such parts. -/
def Facet.quads (f : Facet) (fine : Float) : Array Quad :=
  (f.bits fine).2.map fun ((c, du, dv) : Patch × Float × Float) =>
    let at_ := fun (u v : Float) => let n := f.up u v; (⟨f.skin.at_ u v, n, n⟩ : Spot)
    ⟨at_ (c.u - du) (c.v - dv), at_ (c.u + du) (c.v - dv), at_ (c.u - du) (c.v + dv), at_ (c.u + du) (c.v + dv)⟩

/-- The least that two faces are to turn from each other by at an edge that long for it to stand out: more than the way each looks can
be off by, as it is known only as near as its places are. -/
def sharp (size long : Float) : Float := max 1e-6 (4 * held * size / (long + 1e-300))

/-- Of an edge its parts that stand out: where both faces are the one, all but for what is not told, it draws nothing of its own. -/
def Shell.quads (s : Shell) (i : Nat) : Array Quad :=
  match s.sides[i]! with
  | #[(f, j), (g, k)] =>
    let f := s.facets[f]!; let g := s.facets[g]!; let a := f.uses[j]!; let b := g.uses[k]!
    let least := sharp s.size s.pieces[i]!.length
    let l := s.pieces[i]!.knots.map fun (x : Knot) =>
      let n := f.up x.par[2 * a.slot]! x.par[2 * a.slot + 1]!; let m := g.up x.par[2 * b.slot]! x.par[2 * b.slot + 1]!
      ((⟨x.p, n, m⟩ : Spot), decide ((n.cross m).dot (if a.fwd then x.way else -x.way) > least))
    (Array.range (l.size - 1)).filterMap fun (k : Nat) =>
      let (a, x) := l[k]!; let (b, y) := l[k + 1]!
      if x || y then some ⟨a, b, a, b⟩ else none
  | _ => #[]

/-! ### What is round a part of a face -/

/-- A stretch of what is round a part of a face: where, and its numbers on the sheet, from one number of those two to another; how long
it is, about; seventeen places evenly along it by their numbers, and from where to where the second of those goes. And the line
square to the face at each place: which way that goes, and how it turns about `mid`, over so many even parts of the stretch, of each nine
by Bernstein's polynomials, six numbers to each. -/
structure Bound where
  path : Table
  nums : Table
  a : Float
  b : Float
  long : Float
  marks : Array Pt
  low : Float
  high : Float
  mid : Pt
  parts : Nat
  line : FloatArray
deriving Inhabited

/-- A face, or a part of one; with places within it, each by its numbers; and how much of space goes by on its sheet as either
of those goes from 0 to 1. -/
structure Tile where
  skin : Skin
  out : Bool
  bounds : Array Bound
  inner : Array (Float × Float)
  wide : Float
  high : Float
  /-- the way out of a flat one, the same all over -/
  flat : Option Pt
  /-- of any other plain one, whether that is as its form has it, 1, or against it, -1; else 0 -/
  like : Float
deriving Inhabited

/-- What a polynomial of degree 8 is at nine places evenly along it, as its parts by Bernstein's polynomials, `C(8,k) x^k (1-x)^(8-k)`: a row to
each. (The first and the last are what it is at either end, to the last digit.) -/
def bernstein : Array FloatArray :=
  let rows := (Array.range 9).map fun (i : Nat) => let x := i.real / 8
    (#[1, 8, 28, 56, 70, 56, 28, 8, 1] : Array Float).mapIdx fun (k : Nat) (c : Float) => c * x.pow k.real * (1 - x).pow (8 - k.real)
  let cols := (Array.range 9).map fun (i : Nat) => (solve (rows.mapIdx fun (j : Nat) (r : Array Float) => r.push (if i = j then 1 else 0))).getD #[]
  (Array.range 9).map fun (k : Nat) => ⟨(Array.range 9).map fun (i : Nat) => if k % 8 = 0 then (if i = k then 1 else 0) else cols[i]![k]!⟩

/-- What nine such come to so far along: of `left` more from the `k`th on, `c` what it counts. -/
def bernAt (l : FloatArray) (i : Nat) (y : Float) (left : Nat := 9) (k : Nat := 0) (c : Float := 1) (sum : Float := 0) : Float :=
  match left with
  | 0 => sum
  | left + 1 => bernAt l i y left (k + 1) (c * y * (8 - k.real) / (k.real + 1)) (sum * (1 - y) + c * l.get! (i + k))

/-- Where a polynomial changes sides, as from where to where it does so once, by its parts by Bernstein's polynomials there: nowhere if
those are all on one side, and once if they go over once. Else each half of it is asked. -/
def turnsIn : Nat → Array Float → Float → Float → Array (Float × Float) → Array (Float × Float)
  | deep, l, a, b, out =>
    let up := fun (x : Float) => decide (x ≥ 0)
    let many := (Array.range (l.size - 1)).foldl (fun (n i : Nat) => if up l[i]! != up l[i + 1]! then n + 1 else n) 0
    if many = 0 then out else if many = 1 then out.push (a, b) else
    match deep with
    | 0 => if up l[0]! != up l.back! then out.push (a, b) else out
    | deep + 1 =>
      -- (Each by the means of two next to each other, and of those again.)
      let (low, high, _) := (Array.range (l.size - 1)).foldl (init := (#[l[0]!], #[l.back!], l)) fun (low, high, l) _ =>
        let l := (Array.range (l.size - 1)).map fun (i : Nat) => (l[i]! + l[i + 1]!) / 2
        (low.push l[0]!, high.push l.back!, l)
      let m := (a + b) / 2
      turnsIn deep high.reverse m b (turnsIn deep low a m out)

def upOf (s : Skin) (out : Bool) (u v : Float) : Pt := let n := (s.normal u v).unit; if out then n else -n

def boundOf (s : Skin) (out : Bool) (path nums : Table) (a b : Float) : Bound :=
  let num := fun (x : Float) => nums.at_ (a + (b - a) * x); let at_ := fun (x : Float) => path.at_ (a + (b - a) * x)
  let pts := (Array.range 17).map fun (i : Nat) => at_ (i.real / 16); let marks := (Array.range 17).map fun (i : Nat) => num (i.real / 16)
  let long := (Array.range 16).foldl (fun (d : Float) (i : Nat) => d + (pts[i + 1]! - pts[i]!).len) 1e-300; let mid := pts[8]!
  let l := tabledAll (fun (x : Float) => let q := num x; let n := upOf s out q.x q.y; #[n, (at_ x - mid).cross n]) #[1e-12, 1e-12 * long]
  let parts := max l[0]!.parts l[1]!.parts
  let line := (Array.range parts).foldl (init := FloatArray.emptyWithCapacity (54 * parts)) fun (o : FloatArray) (i : Nat) =>
    let nine := fun (g : Table) => (Array.range 9).map fun (j : Nat) => g.at_ ((i.real + j.real / 8) / parts.real)
    let (n, m) := (nine l[0]!, nine l[1]!)
    bernstein.foldl (init := o) fun (o : FloatArray) (row : FloatArray) =>
      let by_ := fun (g : Array Pt) => (Array.range 9).foldl (fun (p : Pt) (j : Nat) => p + g[j]!.smul (row.get! j)) ⟨0, 0, 0⟩
      let (n, m) := (by_ n, by_ m)
      (((((o.push n.x).push n.y).push n.z).push m.x).push m.y).push m.z
  ⟨path, nums, a, b, long, marks, marks.foldl (fun (m : Float) (q : Pt) => min m q.y) 1e300, marks.foldl (fun (m : Float) (q : Pt) => max m q.y) (-1e300), mid, parts, line⟩

/-- Where some numbers of it are, and the way out there. -/
def Tile.place (t : Tile) (u v : Float) : Pt × Pt := match t.flat with
  | some n => (t.skin.at_ u v, n)
  | none =>
    if t.like != 0 then let p := t.skin.at_ u v; (p, ((t.skin.form.normal p).getD p).smul t.like) else
      let j := t.skin.jet u v; let n := (t.skin.normal u v j).unit; (j.p, if t.out then n else -n)
/-- How fast it goes out at some numbers of it. -/
def Tile.goes (t : Tile) (w : Affine) (u v : Float) : Float := let (p, n) := t.place u v; n.dot (w.at_ p)
def flatWay (s : Skin) (out : Bool) : Option Pt := match s.form with | .plane .. => some (upOf s out 0.5 0.5) | _ => none

def Bound.num (e : Bound) (x : Float) : Pt := e.nums.at_ (e.a + (e.b - e.a) * x)

/-- Whether some numbers are within it: what is round it as straight bits, in no order. -/
def Tile.has (t : Tile) (u v : Float) : Bool :=
  t.bounds.foldl (init := false) fun (odd : Bool) (e : Bound) => if v < e.low || v ≥ e.high then odd else (Array.range 16).foldl (init := odd) fun (odd : Bool) (i : Nat) =>
    let a := e.marks[i]!; let b := e.marks[i + 1]!
    if (a.y > v : Bool) != (b.y > v : Bool) && u < a.x + (v - a.y) / (b.y - a.y) * (b.x - a.x) then !odd else odd

def tileOf (s : Skin) (out : Bool) (bounds : Array Bound) : Tile :=
  let l := bounds.flatMap fun (e : Bound) => #[0.0, 0.25, 0.5, 0.75, 1.0].map e.num
  let lo := l.foldl lower l[0]!; let hi := l.foldl upper l[0]!
  let (u, v) := ((lo.x + hi.x) / 2, (lo.y + hi.y) / 2)
  let t : Tile := ⟨s, out, bounds, #[], 1, 1, flatWay s out, ((s.form.normal (s.at_ u v)).map fun (n : Pt) => if n.dot (upOf s out u v) < 0 then (-1 : Float) else 1).getD 0⟩
  let inner := (Array.range 49).filterMap fun (i : Nat) =>
    let u := lo.x + (hi.x - lo.x) * ((i / 7).real + 0.47) / 7; let v := lo.y + (hi.y - lo.y) * ((i % 7).real + 0.53) / 7
    if t.has u v then some (u, v) else none
  let (a, b) := s.rates u v
  { t with inner, wide := a.len + 1e-12, high := b.len + 1e-12 }

/-- A part of a face cut in two along a line of one of its sheet's numbers. -/
def Tile.halved (t : Tile) (byU : Bool) (x : Float) (tol : Float) : Array Tile := Id.run do
  let num := fun (q : Pt) => if byU then q.x else q.y
  let other := fun (q : Pt) => if byU then q.y else q.x
  let mut low : Array Bound := #[]; let mut high : Array Bound := #[]; let mut cuts : Array Float := #[]
  for e in t.bounds do
    let g := fun (y : Float) => num (e.num y) - x
    let mut at_ : Array Float := #[0]
    for i in [0:16] do
      let mut a := i.real / 16; let mut b := (i + 1).real / 16
      let up : Bool := g a ≥ 0
      if up == (g b ≥ 0 : Bool) then continue
      for _ in [0:50] do
        let m := (a + b) / 2
        if (g m ≥ 0 : Bool) == up then a := m else b := m
      at_ := at_.push ((a + b) / 2); cuts := cuts.push (other (e.num ((a + b) / 2)))
    at_ := at_.push 1
    for i in [1:at_.size] do
      let a := at_[i - 1]!; let b := at_[i]!
      if b - a < 1e-9 then continue
      let part := if at_.size = 2 then e else boundOf t.skin t.out e.path e.nums (e.a + (e.b - e.a) * a) (e.a + (e.b - e.a) * b)
      if g ((a + b) / 2) ≥ 0 then high := high.push part else low := low.push part
  cuts := cuts.qsort (· < ·)
  for i in [1:cuts.size] do
    let a := cuts[i - 1]!; let b := cuts[i]!
    let at_ := fun (y : Float) => let v := a + (b - a) * y; if byU then (⟨x, v, 0⟩ : Pt) else ⟨v, x, 0⟩
    let m := at_ 0.5
    if b - a < 1e-9 || !t.has m.x m.y then continue
    let e := boundOf t.skin t.out (tabled (fun (y : Float) => let q := at_ y; t.skin.at_ q.x q.y) tol) (tabled at_ 1e-13) 0 1
    low := low.push e; high := high.push e
  if low.isEmpty || high.isEmpty then return #[t]
  return #[tileOf t.skin t.out low, tileOf t.skin t.out high]

/-- The same cut along some lines one after another, each across only what has a place in it. -/
def Tile.cut (t : Tile) (p : Float × Float) (cuts : Array (Bool × Float)) (tol : Float) : Array Tile :=
  (cuts.foldl (init := (#[], t)) fun ((l, t) : Array Tile × Tile) ((byU, x) : Bool × Float) =>
    match t.halved byU x tol with
    | #[a, b] => if a.has p.1 p.2 then (l.push b, a) else (l.push a, b)
    | _ => (l, t)) |> fun (l, t) => l.push t

/-- What is between four sides by all of them, each from 0 to 1: two by the second number, where the first is 0 and 1, and two by the
first. -/
def amid (a b c d : Float → Pt) (s r : Float) : Pt :=
  (a r).mix (b r) s + (c s).mix (d s) r - ((c 0).mix (c 1) s).mix ((d 0).mix (d 1) s) r

/-- Whether that goes over no place twice, by the side its two ways turn to at some. (At a corner they may be one.) -/
def unfolded (f : Float → Float → Pt) : Bool :=
  let l := (#[0, 0.1, 0.35, 0.65, 0.9, 1] : Array Float); let h := 1e-3
  let turns := l.flatMap fun (s : Float) => l.filterMap fun (r : Float) =>
    if (s == 0 || s == 1) && (r == 0 || r == 1) then none else
      let x := f (min 1 (s + h)) r - f (max 0 (s - h)) r; let y := f s (min 1 (r + h)) - f s (max 0 (r - h))
      some ((x.x * y.y - x.y * y.x) / (x.len * y.len + 1e-300))
  turns.all (· > 1e-7) || turns.all (· < -1e-7)

/-- The numbers of one with four sides, by two that go from 0 to 1 across it: what is between its sides by all four of them. -/
def Tile.square (t : Tile) : Option (Float → Float → Pt) := do
  -- (All of it between two numbers each way is so however many the pieces round it are.)
  let l := t.bounds.flatMap fun (e : Bound) => #[0.0, 0.25, 0.5, 0.75, 1.0].map e.num
  let lo := l.foldl lower l[0]!; let hi := l.foldl upper l[0]!
  let on := fun (x a b : Float) => min (x - a).abs (x - b).abs < 1e-11
  if t.bounds.all fun (e : Bound) => let l := #[0.0, 0.25, 0.5, 0.75, 1.0].map e.num
      l.all (fun (p : Pt) => on p.x lo.x hi.x && on p.x l[0]!.x l[0]!.x) || l.all fun (p : Pt) => on p.y lo.y hi.y && on p.y l[0]!.y l[0]!.y then
    return fun (s r : Float) => ⟨lo.x + (hi.x - lo.x) * s, lo.y + (hi.y - lo.y) * r, 0⟩
  guard (t.bounds.size = 4)
  let size := fun (p : Pt) => (p.x * t.wide).abs + (p.y * t.high).abs
  let near := 1e-6 * t.bounds.foldl (fun (m : Float) (e : Bound) => m + e.long) 0
  let side := fun (i : Nat) (fwd : Bool) (x : Float) => (t.bounds[i]!).num (if fwd then x else 1 - x)
  -- (Which comes after one, and whether it goes on as that does.)
  let next := fun (p : Pt) (used : Array Nat) => ((Array.range 4).flatMap fun (i : Nat) => #[(i, true), (i, false)]).find? fun ((i, fwd) : Nat × Bool) =>
    !used.contains i && size (side i fwd 0 - p) < near
  let a := side 0 true
  let (i, x) ← next (a 1) #[0]; let b := side i x
  let (j, y) ← next (b 1) #[0, i]; let c := side j y
  let (k, z) ← next (c 1) #[0, i, j]; let d := side k z
  guard (size (d 1 - a 0) < near)
  return fun (r s : Float) => amid a (c <| 1 - ·) (d <| 1 - ·) b s r

/-- An edge in parts that each go evenly along the line between their ends: cut where it has turned far from the way it set out. -/
def Piece.runs (q : Piece) (size : Float) : Array (Float → Knot) := Id.run do
  let l := q.knots
  let mut out : Array (Float → Knot) := #[]
  let mut i := 0
  for _ in [0:l.size] do
    if i + 1 ≥ l.size then break
    let o := (l[i]!).p
    let first := ((l[i + 1]!).p - o).unit
    let mut j := i + 1
    for _ in [0:l.size] do
      if j + 1 ≥ l.size || ((l[j + 1]!).p - (l[j]!).p).unit.dot first < 0.6 then break
      j := j + 1
    if j + 4 ≥ l.size && (Array.range (l.size - 1 - j)).all fun (k : Nat) => ((l[j + k + 1]!).p - (l[j + k]!).p).unit.dot first > 0.4 then j := l.size - 1
    let part := l.extract i (j + 1)
    let d := ((part.back!).p - o).unit; let len := ((part.back!).p - o).len
    let far := part.map fun (k : Knot) => (k.p - o).dot d
    out := out.push fun (t : Float) => Id.run do
      if t ≤ 0 then return part[0]!
      if t ≥ 1 then return part.back!
      let c := t * len
      let k := Id.run do
        for k in [1:part.size] do if far[k]! ≥ c then return k
        return part.size - 1
      let x := part[k - 1]!; let y := part[k]!
      -- How far on between those two: by the cubic, which is next to the edge, and then by what that is off there.
      let on := fun (a : Float) => (cubic x y a - o).dot d - c
      let mut a := 0.0; let mut b := 1.0
      for _ in [0:40] do
        let m := (a + b) / 2
        if on m < 0 then a := m else b := m
      let mut m := (a + b) / 2
      let mut best := x
      for _ in [0:4] do
        let some z := q.on x y m | break
        best := z
        let off := (z.p - o).dot d - c
        if off.abs < 1e-11 * size then break
        m := max 0 (min 1 (m - off * 2e-4 / (on (m + 1e-4) - on (m - 1e-4))))
      return best
    i := j
  return out

/-- A part of an edge held as tables: where it is, and its numbers on the sheets of two of its uses. Each is to be held as near as
a sheet is in space, and no nearer, for the edge is not known so; and in few parts: a place at an end that is off spoils only the
part it is in, the same of all three. -/
def Piece.held (q : Piece) (f : Float → Knot) (uses : Array (Skin × Nat)) (size : Float) : Array Table :=
  let x := f 0.5; let tol := size * Net.held
  let num := fun (k : Knot) (slot : Nat) => (⟨k.par[2 * slot]!, k.par[2 * slot + 1]!, 0⟩ : Pt)
  tabledAll (fun (t : Float) => let k := f t; #[k.p] ++ uses.map fun ((_, slot) : Skin × Nat) => num k slot)
    (#[tol] ++ uses.map fun ((s, slot) : Skin × Nat) => let y := num x slot; let (a, b) := s.rates y.x y.y; tol / (max a.len b.len + 1e-300)) 4

/-! ### Where it goes along itself -/

/-- A zero of a function between two places it is on either side of it at. -/
def zeroIn (f : Float → Float) (a b : Float) : Float := Id.run do
  let mut a := a; let mut b := b; let mut fa := f a; let mut fb := f b
  let up : Bool := fa ≥ 0
  for k in [0:80] do
    if fa == 0 then return a
    if fb == 0 then return b
    if (b - a).abs < 1e-14 then break
    let m := if k % 4 = 3 || fa == fb then (a + b) / 2 else max (min a b) (min (max a b) (a - fa * (b - a) / (fb - fa)))
    let y := f m
    if (y - 0).abs < 1e-15 then return m
    if (y ≥ 0 : Bool) == up then
      if (m - a).abs < 1e-15 then return m
      a := m; fa := y; fb := fb * 0.5
    else
      if (m - b).abs < 1e-15 then return m
      b := m; fb := y; fa := fa * 0.5
  return (a + b) / 2

/-- How fast the face goes out along it at a moment: as fast as its line there goes along itself, which is that line's six numbers by the six of how
the body goes, and so one polynomial over each of its parts: each by nine of Bernstein's. -/
def Bound.outs (e : Bound) (w : Affine) : FloatArray :=
  go (w.at_ e.mid) ⟨(w.y.z - w.z.y) / 2, (w.z.x - w.x.z) / 2, (w.x.y - w.y.x) / 2⟩ (9 * e.parts) 0 (FloatArray.emptyWithCapacity (9 * e.parts))
where go (v o : Pt) : Nat → Nat → FloatArray → FloatArray
  | 0, _, l => l
  | left + 1, i, l => let g := fun (k : Nat) => e.line.get! (i + k)
    go v o left (i + 6) (l.push (g 0 * v.x + g 1 * v.y + g 2 * v.z + g 3 * o.x + g 4 * o.y + g 5 * o.z))
def Bound.out (e : Bound) (w : Affine) (x : Float) : Float :=
  let y := x * e.parts.real; let i := min (e.parts - 1) (max 0 y).floor.toUInt64.toNat
  bernAt (e.outs w) (9 * i) (y - i.real)

/-- Where along it the face goes along itself at a moment, one place to each: the part that is in, and from where to where of that. -/
def Bound.spans (e : Bound) (l : FloatArray) : Array (Nat × Float × Float) :=
  (Array.range e.parts).foldl (init := #[]) fun (out : Array (Nat × Float × Float)) (i : Nat) =>
    let own := (Array.range 9).map fun (k : Nat) => l.get! (9 * i + k)
    if own.all (· ≥ 0) || own.all (· < 0) then out else out ++ (turnsIn 40 own 0 1 #[]).map fun ((a, b) : Float × Float) => (i, a, b)

/-- How many those are, twice, and one more if the face goes out where it begins: as none are left both before they come and after they
are gone, but the face then goes the other way. -/
def Bound.seen (e : Bound) (w : Affine) : Nat := let l := e.outs w; 2 * (e.spans l).size + if l.get! 0 ≥ 0 then 1 else 0

/-- Those places. -/
def Bound.roots (e : Bound) (w : Affine) : Array Float :=
  let l := e.outs w; (e.spans l).map fun ((i, a, b) : Nat × Float × Float) => (i.real + zeroIn (bernAt l (9 * i)) a b) / e.parts.real
/-- The `k`th of them. (One that is just gone is at the end it went past.) -/
def Bound.root (e : Bound) (w : Affine) (k : Nat) : Float :=
  (e.roots w)[k]?.getD (let l := e.outs w; if (l.get! 0).abs < (l.get! (l.size - 1)).abs then 0 else 1)

/-- What is told by some numbers, over the stretches on which it stays as it is, of one from `a` to `b` looked at in `n` steps. -/
def staying (f : Float → Array Nat) (a b : Float) (n : Nat) : Array (Float × Float × Array Nat) := Id.run do
  let mut out := #[]
  let mut from_ := a; let mut at_ := a; let mut now := f a
  for i in [0:n] do
    -- (At no round numbers, as things often happen at those.)
    let next := if i + 1 = n then b else a + (b - a) * ((i + 1).real + 0.1237) / n.real
    let mut todo := #[(next, f next)]
    for _ in [0:600] do
      let some (b, l) := todo.back? | break
      if l == now then at_ := b; todo := todo.pop
      else if b - at_ < 3e-16 then
        out := out.push (from_, at_, now); from_ := b; at_ := b; now := l; todo := todo.pop
      else let m := (at_ + b) / 2; todo := todo.push (m, f m)
  return out.push (from_, b, now)

/-- From one moment to another by a number from 0 to 1: as the root of the time from a moment that is so much before the first, and
of that to one so much after the second. Evenly, but for nothing, if both are far off. -/
def easy (far : Float × Float) (a b s : Float) : Float :=
  let all := far.1 + (b - a) + far.2
  let x := (far.1 / all).sqrt.asin; let y := (far.2 / all).sqrt.acos
  let z := (x + (y - x) * s).sin
  max a (min b (a - far.1 + all * z * z))

/-- How far before and after two moments it is that something goes as the root of the time from: what begins or ends there, as where a
line comes onto a curve, even if it is another part of that by now. Each is one of the moments `at_` which anything begins or ends at, if
about there. -/
def rooted (f : Float → Pt) (at_ : Array Float) (a b : Float) : Float × Float :=
  let none_ := 1e3 * (b - a)
  -- (How much it goes from 1 to 4 steps on, by that from 4 to 9: as much at a root, and 3/5 of it if evenly.)
  let much := fun (far : Float) => 0.6 * ((far + 4).sqrt + (far + 9).sqrt) / ((far + 1).sqrt + (far + 4).sqrt)
  let look := fun (a h : Float) => let p := f (a + h); let q := f (a + 4 * h); let r := f (a + 9 * h)
    let far := fun (x y z : Float) =>
      let m := (y - x) / (z - y)
      if (y - x).abs < 1e-12 || !(m > much 1e8) then none_ else Id.run do
        let mut x := 0.0; let mut y := 1e4
        for _ in [0:40] do
          let z := (x + y) / 2
          if much (z * z) > m then x := z else y := z
        return min none_ (x * x * h.abs)
    let d := min (far p.x q.x r.x) (far p.y q.y r.y)
    at_.foldl (init := if d < 3 * h.abs then 0 else d) fun (d : Float) (t : Float) =>
      let e := if h > 0 then a - t else t - a
      if e > 0 && (e - d).abs < 0.3 * e then e else d
  (look a (1e-5 * (b - a)), look b (-1e-5 * (b - a)))

namespace Filling

/-- The stretches of time some even steps that are open make, each with how many. -/
def stretches (l : Array Bool) : Array (Float × Float × Nat) := Id.run do
  let mut out : Array (Float × Float × Nat) := #[]
  let mut many := 0
  for i in [0:l.size + 1] do
    if i < l.size && l[i]! then many := many + 1; continue
    if many > 0 then out := out.push ((i - many).real / l.size.real, i.real / l.size.real, many)
    many := 0
  return out

/-- A part of a sheet as a ball, with some more than its border tells. -/
def roundOf (f : Float → Float → Pt) (a b c d : Float) : Pt × Float :=
  let x := (a + b) / 2; let y := (c + d) / 2
  let p := f x y
  (p, 1.3 * (#[(a, c), (a, y), (a, d), (x, c), (x, d), (b, c), (b, y), (b, d)] : Array (Float × Float)).foldl
    (fun (r : Float) ((u, v) : Float × Float) => max r (f u v - p).len) 0)

/-- Whether a part of a sheet is buried, all of it for sure: by one question, or by each of its quarters. -/
def buries (w : Filling) (f : Float → Float → Pt) : Nat → Float → Float → Float → Float → Bool
  | 0, a, b, c, d => let (p, r) := roundOf f a b c d; w.holds p r
  | deep + 1, a, b, c, d =>
    let (p, r) := roundOf f a b c d
    let x := (a + b) / 2; let y := (c + d) / 2
    w.holds p r || (w.holds p 0 && buries w f deep a x c y && buries w f deep x b c y && buries w f deep a x y d && buries w f deep x b y d)

/-- Where a face goes along itself at a moment from one place on what is round it, it comes to another: followed from there by
small steps, and the nearest to where it leaves; with the way there. -/
def across (w : Filling) (t : Tile) (time : Float) (ends : Array (Float × Float)) (i : Nat) : Nat × Array (Float × Float) := Id.run do
  let v := w.goes time
  let g := t.goes v
  let (x0, y0) := ends[i]!
  let far := fun (x y a b : Float) => ((x - a) * t.wide).abs + ((y - b) * t.high).abs
  let long := ends.foldl (fun (m : Float) ((a, b) : Float × Float) => max m (far x0 y0 a b)) 0
  let mut step := long / 40
  let mut x := x0; let mut y := y0; let mut dx := 0.0; let mut dy := 0.0; let mut way := #[(x0, y0)]
  for _ in [0:400] do
    let h := 1e-5
    -- (Both in lengths on the sheet.)
    let gx := (g (x + h) y - g (x - h) y) / (2 * h * t.wide); let gy := (g x (y + h) - g x (y - h)) / (2 * h * t.high)
    let l := (gx * gx + gy * gy).sqrt + 1e-300
    let mut ex := -gy / l; let mut ey := gx / l
    -- (In from where it begins, and on as it went.)
    let turn : Bool := if way.size = 1 then !t.has (x + 0.1 * step * ex / t.wide) (y + 0.1 * step * ey / t.high) else ex * dx + ey * dy < 0
    if turn then
      ex := -ex
      ey := -ey
    let u := x + step * ex / t.wide; let v := y + step * ey / t.high
    let off := g u v
    let u := u - off * gx / (l * l * t.wide); let v := v - off * gy / (l * l * t.high)
    -- (Out of it, it is followed to where it goes out: there two places may be near each other.)
    if !t.has u v then
      if step < long * 1e-5 then break
      step := step / 4
    else
      x := u; y := v; dx := ex; dy := ey; way := way.push (x, y)
  let mut best := i; let mut least := 1e300
  for j in [0:ends.size] do
    let (a, b) := ends[j]!
    if j != i && far x y a b < least then least := far x y a b; best := j
  return (best, way.push ends[best]!)

/-- Which of a tile's places on what is round it go together at a moment, each once: each by which stretch it is on and which of
its places there, with the way from the one to the other. None if they do not go two and two. -/
def pairs (w : Filling) (t : Tile) (time : Float) (num : Array Nat) : Option (Array ((Nat × Nat) × (Nat × Nat)) × Array (Array (Float × Float))) := do
  let l : Array (Nat × Nat) := (Array.range num.size).flatMap fun (i : Nat) => (Array.range num[i]!).map fun (k : Nat) => (i, k)
  guard (l.size % 2 = 0)
  let v := w.goes time
  let ends := l.map fun ((i, k) : Nat × Nat) => let e := t.bounds[i]!; let q := e.num (e.root v k); (q.x, q.y)
  -- (Of two on a flat one it is straight.)
  if l.size = 2 && t.flat.isSome then return (#[(l[0]!, l[1]!)], #[ends])
  let to := (Array.range l.size).map fun (i : Nat) => w.across t time ends i
  guard ((Array.range l.size).all fun (i : Nat) => to[i]!.1 != i && to[to[i]!.1]!.1 = i)
  let one := (Array.range l.size).filter fun (i : Nat) => i < to[i]!.1
  return (one.map fun (i : Nat) => (l[i]!, l[to[i]!.1]!), one.map fun (i : Nat) => to[i]!.2)

/-- A way as one polynomial of some degree, about, as fast all along. -/
def guideOf (t : Tile) (way : Array (Float × Float)) (deg : Nat) : Table := Id.run do
  let mut so : Array Float := #[0]
  for i in [1:way.size] do
    let (a, b) := way[i - 1]!; let (c, d) := way[i]!
    let x := (c - a) * t.wide; let y := (d - b) * t.high
    so := so.push (so.back! + (x * x + y * y).sqrt)
  let mut l : Array Pt := #[]; let mut i := 1
  for k in [0:deg + 1] do
    let x := so.back! * k.real / deg.real
    while i + 1 < so.size && so[i]! < x do i := i + 1
    let y := max 0 (min 1 ((x - so[i - 1]!) / (so[i]! - so[i - 1]! + 1e-300)))
    let (a, b) := way[i - 1]!; let (c, d) := way[i]!
    l := l.push ⟨a + (c - a) * y, b + (d - b) * y, 0⟩
  let pts := (Array.range 9).foldl (init := FloatArray.empty) fun (o : FloatArray) (j : Nat) =>
    let x := j.real * deg.real / 8
    let p := (Array.range (deg + 1)).foldl (init := (⟨0, 0, 0⟩ : Pt)) fun (p : Pt) (k : Nat) =>
      p + (l[k]!).smul ((Array.range (deg + 1)).foldl (init := 1.0) fun (m : Float) (i : Nat) => if i = k then m else m * (x - i.real) / (k.real - i.real))
    ((o.push p.x).push p.y).push p.z
  return ⟨pts, 1⟩

/-- What a part of a face draws from one moment to another between two places on what is round it, told square to a guide that is
about the way between them, moved to be at both; and whether it is near enough to that, and nowhere far from along it, in the
middle of that time, and all of it. -/
def wall (w : Filling) (t : Tile) (p q : Nat × Nat) (guide : Table) (moments : Array Float) (a b : Float) : (Float → Float → Float × Float × Float) × Bool × Bool :=
  let e := t.bounds[p.1]!; let f := t.bounds[q.1]!
  let places := fun (time : Float) => let v := w.goes time; (⟨e.root v p.2, f.root v q.2, 0⟩ : Pt)
  let slow := rooted places moments a b
  let ends := tabled (fun (s : Float) => places (easy slow a b s))
    (w.shell.size * held / max e.long f.long) 4
  let g0 := guide.at_ 0; let g1 := guide.at_ 1
  let long := (Array.range 8).foldl (init := 1e-300) fun (d : Float) (i : Nat) =>
    let x := guide.at_ (i.real / 8); let y := guide.at_ ((i + 1).real / 8); d + (((y.x - x.x) * t.wide).abs + ((y.y - x.y) * t.high).abs)
  -- (Turned and stretched as its two ends are, so that one that shrinks to nothing keeps its shape; but of one that comes back to near
  -- where it began those tell nothing of it.)
  let onSheet := fun (p : Pt) => (⟨p.x * t.wide, p.y * t.high, 0⟩ : Pt)
  let chord := onSheet (g1 - g0); let wide := chord.dot chord + 1e-300; let apart : Bool := wide.sqrt > 0.3 * long
  let at_ := fun (s r : Float) =>
    let time := easy slow a b s; let v := w.goes time
    let g := t.goes v
    let z := ends.at_ s
    let m := e.num z.x; let n := f.num z.y
    -- (All of it is told by how long it is by then: one that shrinks to nothing, as into a corner, is there at last.)
    let long := if apart then long * min 1 ((onSheet (n - m)).len / wide.sqrt) else long; let least := 1e-2 * held * w.shell.size
    if r == 0 || long < 10 * least then ((m.x, m.y, time), 1.0) else if r == 1 then ((n.x, n.y, time), 1.0) else
      let moved := if apart then fun (r : Float) => let d := onSheet (guide.at_ r - g0); let w := onSheet (n - m)
          let x := (w.x * chord.x + w.y * chord.y) / wide; let y := (w.y * chord.x - w.x * chord.y) / wide
          m + ⟨(d.x * x - d.y * y) / t.wide, (d.x * y + d.y * x) / t.high, 0⟩
        else fun (r : Float) => guide.at_ r + (m - g0).smul (1 - r) + (n - g1).smul r
      let c := moved r; let d := moved (r + 1e-3) - moved (r - 1e-3)
      -- (Square to the guide on the sheet, `y` a length there.)
      let dx := -d.y * t.high; let dy := d.x * t.wide; let l := (dx * dx + dy * dy).sqrt + 1e-300
      let dx := dx / l / t.wide; let dy := dy / l / t.high
      Id.run do
        let h := 1e-4 * long
        let mut x := 0.0; let mut y := h; let mut fx := g c.x c.y; let mut fy := g (c.x + y * dx) (c.y + y * dy)
        for _ in [0:14] do
          if fx == fy then break
          let z := max (y - 0.2 * long) (min (y + 0.2 * long) (y - fy * (y - x) / (fy - fx)))
          if !z.isFinite then return ((c.x, c.y, time), 0)
          x := y; fx := fy; y := z
          -- (The next would move it by about the square of this.)
          if (y - x).abs < max (1e-7 * long) least then break
          fy := g (c.x + y * dx) (c.y + y * dy)
        -- (With how much of what it changes by there it does along that way: all of it where it goes as the guide.)
        let u := c.x + y * dx; let v := c.y + y * dy
        let gu := (g (u + h / t.wide) v - g (u - h / t.wide) v); let gv := (g u (v + h / t.high) - g u (v - h / t.high))
        return ((u, v, time), if (y - x).abs < max (1e-6 * long) (10 * least) && y.abs < 0.25 * long then
          (gu * dx * t.wide + gv * dy * t.high).abs / ((gu * gu + gv * gv).sqrt + 1e-300) else 0)
  let good := fun (s : Float) => t.flat.isSome ||
    (#[0.002, 0.01, 0.03, 0.06] : Array Float).all (fun (r : Float) => (at_ s r).2 > 0.8 && (at_ s (1 - r)).2 > 0.8) &&
      (Array.range 24).all fun (i : Nat) => (at_ s ((i.real + 2) / 27)).2 > 0.8
  let first := good 0.5
  (fun (s r : Float) => (at_ s r).1, first, first && (#[0, 0.04, 0.25, 0.75, 0.96, 1] : Array Float).all good)

/-- How fast a part of a face goes out at a place of it. -/
def outAt (w : Filling) (t : Tile) (u v time : Float) : Float := t.goes (w.goes time) u v

/-- A part of a face where each place goes along itself once from one moment to another, told by when that is: what it draws is as
smooth there as how the moment changes from place to place, also where the lines of one moment come together and part another way.
(`within`: it ends at the lines of those two moments, where it is told by them.) -/
def timed (w : Filling) (t : Tile) (at_ : Float → Float → Pt) (a b : Float) (within : Bool := false) : Option (Float → Float → Float × Float × Float) := do
  let g := fun (p : Pt) (x : Float) => w.outAt t p.x p.y x
  let l := (if within then #[0.03, 0.5, 0.97, 0.25, 0.75, 0.1, 0.9] else #[0, 0.5, 1, 0.25, 0.75, 0.1, 0.9] : Array Float)
  let places := l.flatMap fun (r : Float) => l.map fun (s : Float) => at_ r s
  let up : Bool := g places[0]! a < 0
  guard (places.all fun (p : Pt) => (g p a < 0 : Bool) == up && (g p b < 0 : Bool) != up)
  let h := 1e-3 * (b - a)
  let fast := places.map fun (p : Pt) => let x := zeroIn (g p) a b; (if up then 1 else -1) * (g p (x + h) - g p (x - h))
  guard (fast.foldl min 1e300 > 0.2 * fast.foldl max 0)
  -- (Once only.)
  guard (places.all fun (p : Pt) => let x := zeroIn (g p) a b
    (#[0.2, 0.4, 0.6, 0.8] : Array Float).all fun (k : Float) => (g p (a + (x - a) * k) < 0 : Bool) == up && (g p (b + (x - b) * k) < 0 : Bool) != up)
  return fun (r s : Float) => let p := at_ r s
    (p.x, p.y, if (g p a < 0 : Bool) != up then a else if (g p b < 0 : Bool) == up then b else zeroIn (g p) a b)

/-- What such a wall draws, in sheets with two ways all over. Where the line it has at its first or its last moment touches what is round
the face there, its end goes off along it as the root of the time, and told by that all of the sheet sets out along the line. So it
is told by the part of the face between the two lines and what is round it, each by its own number, and by when each place of that goes along
itself; and by two halves of that where both ends do so. (None where that goes over itself: in less time it does not.) -/
def parted (w : Filling) (t : Tile) (p q : Nat × Nat) (f : Float → Float → Float × Float × Float) (a b : Float) :
    Option (Array (Float → Float → Float × Float × Float)) := Id.run do
  let on := fun (s r : Float) => let (u, v, _) := f s r; (⟨u, v, 0⟩ : Pt)
  let long := fun (d : Pt) => (⟨d.x * t.wide, d.y * t.high, 0⟩ : Pt)
  let sine := fun (x y : Pt) => ((long x).cross (long y)).len / ((long x).len * (long y).len + 1e-300)
  let off := fun (s : Float) => if s < 0.5 then 1e-3 else 1 - 1e-3
  let lies := fun (s : Float) => (long (on s 1 - on s 0)).len > 1e-5 * w.shell.size &&
    (#[0.2, 0.5, 0.8] : Array Float).all fun (r : Float) =>
      let x := sine (on (off s) r - on s r) (on s (r + 0.01) - on s (r - 0.01))
      -- (One that goes off nearly along its line all the time is only thin.)
      x < 0.02 && x < 0.1 * sine (on 0.501 r - on 0.5 r) (on 0.5 (r + 0.01) - on 0.5 (r - 0.01))
  if !(lies 0 || lies 1) then return some #[f]
  let side := fun (p : Nat × Nat) => let e := t.bounds[p.1]!
    let x := e.root (w.goes a) p.2; let y := e.root (w.goes b) p.2; fun (s : Float) => e.num (x + (y - x) * s)
  let (first, last) := (side p, side q)
  if #[(0.0, 0.0), (1, 0), (0, 1), (1, 1)].any fun ((s, r) : Float × Float) =>
    (long ((if r == 0 then first else last) s - on s r)).len > 1e-7 * w.shell.size then return some #[f]
  let both := (#[0, 1] : Array Float).any fun (s : Float) => lies s &&
    sine (first (off s) - first s) (on s 0.001 - on s 0) < 0.02 && sine (last (off s) - last s) (on s 0.999 - on s 1) < 0.02
  let middle := fun (s : Float) => (on 0 0.5).mix (on 1 0.5) s
  let put := fun (x y : Float) => amid (fun (r : Float) => on 0 (x + (y - x) * r)) (fun (r : Float) => on 1 (x + (y - x) * r))
  let l := if both then #[put 0 0.5 first middle, put 0.5 1 middle last] else #[put 0 1 first last]
  if !l.all (fun (g : Float → Float → Pt) => unfolded fun (s r : Float) => long (g s r)) then return none
  let l := l.map (w.timed t · a b true)
  return some (if l.all (·.isSome) then l.filterMap id else #[f])

/-- A larger wall that such a one, told by where and when, is a part of: the lines of the same moments, over all the stretch of the straight
way between its two ends that any of them takes, so on past what is round the face where one ends before another; each place by
how far along that way it is, and square to it where the face goes along itself. Nothing, where it does not come there. -/
def wider (w : Filling) (t : Tile) (f : Float → Float → Float × Float × Float) (a b : Float) : Float → Float → Float × Float × Float :=
  let on := fun (s r : Float) => let (u, v, _) := f s r; (⟨u * t.wide, v * t.high, 0⟩ : Pt)
  let o := (on 0 0).mix (on 1 0) 0.5; let d := ((on 0 1).mix (on 1 1) 0.5 - o).unit; let n : Pt := ⟨-d.y, d.x, 0⟩
  let far := (Array.range 9).flatMap fun (i : Nat) => (Array.range 9).map fun (j : Nat) => (on (i.real / 8) (j.real / 8) - o).dot d
  let lo := far.foldl min 1e300; let hi := far.foldl max (-1e300)
  let line := fun (s : Float) => let p := on s 0; let q := on s 1; fun (x : Float) =>
    ((p - o).dot n) + ((q - p).dot n) * (x - (p - o).dot d) / ((q - p).dot d + 1e-300)
  let (first, last) := (line 0, line 1)
  fun (s r : Float) => Id.run do
    let time := a + (b - a) * s; let x := lo + (hi - lo) * r
    let at_ := fun (y : Float) => let p := o + d.smul x + n.smul y; (p.x / t.wide, p.y / t.high)
    let g := fun (y : Float) => let (u, v) := at_ y; w.outAt t u v time
    let h := 1e-3 * (hi - lo)
    let mut y := first x * (1 - s) + last x * s; let mut z := y + h; let mut fy := g y; let mut fz := g z
    for _ in [0:20] do
      if fy == fz then break
      let next := z - fz * (z - y) / (fz - fy)
      y := z; fy := fz; z := next; fz := g z
      if (z - y).abs < 1e-12 * w.shell.size then break
    let (u, v) := at_ (if (z - y).abs < 1e-9 * w.shell.size then z else 0 / 0)
    return (u, v, time)

/-- Where and when between two moments lines along which a part of a face goes along itself come together and part another way, or
one goes round nothing: where they go no way at all, looked for from some places; and the lines to cut the face along so that what is
about it is told by when each place goes along itself, from when to when: as much of a longer stretch as lets that be the most of the
face, as the less the lines beside it bend. -/
def turnOf (w : Filling) (t : Tile) (from_ : Array (Float × Float)) (a b : Float) (all : Float × Float) :
    Option (Float × Float × (Float × Float) × Array (Bool × Float)) := do
  guard t.flat.isNone
  let l := t.bounds.flatMap (·.marks)
  let lo := l.foldl lower l[0]!; let hi := l.foldl upper l[0]!; let wide := hi - lo
  let m := (a + b) / 2
  let rates := fun (u v time : Float) =>
    let g := fun (x y : Float) => w.outAt t (u + x * wide.x) (v + y * wide.y) time
    let h := 1e-3
    #[g 0 0, (g h 0 - g (-h) 0) / (2 * h), (g 0 h - g 0 (-h)) / (2 * h)]
  let slow := fun ((u, v) : Float × Float) => let x := rates u v m; x[0]!.abs + x[1]!.abs + x[2]!.abs
  -- (From those that are the nearest to being such, till one leads to it.)
  let starts := ((from_.map fun (p : Float × Float) => (p, slow p)).qsort fun x y => x.2 < y.2).extract 0 8
  let (u, v, time) ← starts.findSome? fun (((u0, v0), _) : (Float × Float) × Float) => do
    let x ← root (fun (x : Array Float) => (rates (u0 + x[0]! * wide.x) (v0 + x[1]! * wide.y) (m + x[2]!)).map (· / (w.step * w.n.real)))
      #[0, 0, 0] 1 1e-7
    let u := u0 + x[0]! * wide.x; let v := v0 + x[1]! * wide.y; let time := m + x[2]!
    -- (Or a little beside the face, for what that does to the lines on it: from the nearest there is on it.)
    let near := fun (x lo hi : Float) => max (lo + 0.01 * (hi - lo)) (min (hi - 0.01 * (hi - lo)) x)
    let (x, y) := (near u lo.x hi.x, near v lo.y hi.y)
    guard ((x - u).abs < 0.2 * wide.x && (y - v).abs < 0.2 * wide.y && t.has x y && a < time && time < b)
    return (x, y, time)
  -- As much about it as can be told so; up to the border, if that is near.
  let about := fun (r : Float) =>
    let cut := fun (x lo hi : Float) => let d := r * (hi - lo); (if x - 1.4 * d < lo then lo else x - d, if x + 1.4 * d > hi then hi else x + d)
    (cut u lo.x hi.x, cut v lo.y hi.y)
  let spans := (#[1, 0.5, 0.25, 0.1, 0.05, 0.02, 0.01] : Array Float).map (fun (k : Float) => (time + (all.1 - time) * k, time + (all.2 - time) * k)) |>.push (a, b)
  let (r, a, b) ← (Array.range 9).findSome? fun (i : Nat) =>
    let r := 0.35 * (0.6 : Float) ^ i.real; let ((a0, a1), (b0, b1)) := about r
    spans.findSome? fun ((a, b) : Float × Float) =>
      if (w.timed t (fun (x y : Float) => ⟨a0 + (a1 - a0) * x, b0 + (b1 - b0) * y, 0⟩) a b).isSome then some (r, a, b) else none
  let ((a0, a1), (b0, b1)) := about r
  let cuts := (if a0 > lo.x then #[(true, a0)] else #[]) ++ (if a1 < hi.x then #[(true, a1)] else #[]) ++
    (if b0 > lo.y then #[(false, b0)] else #[]) ++ (if b1 < hi.y then #[(false, b1)] else #[])
  guard !cuts.isEmpty
  return (a, b, (u, v), cuts)

/-- Across which of its sheet's numbers a part of a face is to be halved for a way over it that bends too much, and where: across the
straight way, where it is the furthest from that. -/
def bendOf (t : Tile) (way : Array (Float × Float)) : Bool × Float :=
  let (a, b) := way[0]!; let (c, d) := way.back!
  let x := (c - a) * t.wide; let y := (d - b) * t.high
  let off := fun (p : Float × Float) => (((p.1 - a) * t.wide * y - (p.2 - b) * t.high * x).abs : Float)
  let (u, v) := way.foldl (fun (m p : Float × Float) => if off m < off p then p else m) (a, b)
  if x.abs > y.abs then (true, u) else (false, v)

/-- What is drawn from one moment to another, as nets; nothing if it is buried. One whose two ways are one at a corner, as where a line
touches what it ends at, is a part of a larger one that has two everywhere, if such is told: not so near there, but as good all over. -/
def drawn (w : Filling) (f : Float → Float → Pt) (wide : Option (Float → Float → Pt) := none) : Array Skin :=
  if w.buries f 4 0 1 0 1 then #[] else
    let tol := w.shell.size * held
    let sine := fun (s : Skin) (u v : Float) => let (a, b) := s.rates u v; (a.cross b).len / (a.len * b.len + 1e-300)
    -- (The least square its two ways are to each other, at so many places each way.)
    let least := fun (s : Skin) (n : Nat) => (Array.range (n * n)).foldl (init := (1 : Float)) fun (m : Float) (i : Nat) =>
      min m (sine s ((i / n).real / (n - 1).real) ((i % n).real / (n - 1).real))
    (netted f tol).map fun (s : Skin) =>
      let own := least s 2
      if own > 1e-3 then s else match wide.map (netted · tol) with
        | some #[g] => if least g 5 > 100 * own then { s with jets := { told := s.jets.told, wide := some g.at_ } } else s
        | _ => s

/-- The sheets a part of a face draws over some stretches of time, of those that are not buried, each to be worked out yet; and the
stretches for which the way across it is none to go by, or one goes round within it, each with a place and the lines about that it
is to be cut along: but if it is the `last`. (`at_`: when anything is known to begin or end.) -/
def wallsOf (w : Filling) (times : Array (Float × Float × Nat)) (at_ : Array Float) (last : Bool) (t : Tile) :
    Array (Unit → Array Skin) × Array (Float × Float × (Float × Float) × Array (Bool × Float)) × Array Float := Id.run do
  let l := t.bounds.flatMap fun (e : Bound) => #[e.num 0, e.num 0.5, e.num 1]
  let lo := l.foldl lower l[0]!; let hi := l.foldl upper l[0]!
  let byU : Bool := (hi.x - lo.x) * t.wide > (hi.y - lo.y) * t.high
  let middle := if byU then (lo.x + hi.x) / 2 else (lo.y + hi.y) / 2
  let mut out : Array (Unit → Array Skin) := #[]; let mut more : Array (Float × Float × (Float × Float) × Array (Bool × Float)) := #[]
  let put := fun (f : Float → Float → Float × Float × Float) (s r : Float) => let (u, v, time) := f s r; w.motion.move time (t.skin.at_ u v)
  let drawn := fun (f : Float → Float → Float × Float × Float) (_ : Unit) => w.drawn (put f)
  let square := t.square
  let mut times := times
  if let some f := square then
    for (a, b, many) in times do
      if let some g := w.timed t f a b then
        out := out.push (drawn g); times := times.filter (· != (a, b, many))
  if times.isEmpty then return (out, more, at_)
  let stays := times.map fun ((a, b, many) : Float × Float × Nat) =>
    staying (fun (x : Float) => let v := w.goes x; t.bounds.map fun (e : Bound) => e.seen v) a b many
  let moments := at_ ++ stays.flatMap fun (l : Array (Float × Float × Array Nat)) => l.map (·.1)
  for ((from_, to, _), l) in times.zip stays do
   let (out', more') := (out, more)
   -- (Cut where lines turn for as long as that takes, it is told anew for all of the stretch.)
   let cutting := fun ((a, b, c) : Float × Float × (Float × Float) × Array (Bool × Float)) =>
     more' ++ (#[(from_, a, (0, 0), #[]), (a, b, c), (b, to, (0, 0), #[])] : Array (Float × Float × (Float × Float) × Array (Bool × Float))).filter fun x => x.2.1 > x.1
   let mut anew := false
   for (a, b, seen) in l do
    if anew then break
    let num := seen.map (· / 2)
    let sum := num.foldl (· + ·) 0
    if sum % 2 = 1 || b - a < 1e-9 then continue
    if sum = 0 then
      -- (One that goes round within it comes to nothing round it.)
      if last then continue
      let other := (Array.range 4).findSome? fun (i : Nat) =>
        let v := w.goes (a + (b - a) * (i.real + 0.5) / 4)
        let up : Bool := t.bounds[0]!.out v 0.3 ≥ 0
        t.inner.find? fun ((x, y) : Float × Float) => (t.goes v x y ≥ 0 : Bool) != up
      if let some (x, y) := other then
        match w.turnOf t #[(x, y)] a b (from_, to) with
        | some c => out := out'; more := cutting c; anew := true
        | none => more := more.push (a, b, (x, y), #[(byU, if byU then x else y)])
      continue
    let mut todo := #[(a, b)]
    for _ in [0:256] do
      let some (a, b) := todo.back? | break
      todo := todo.pop
      let halves := (todo.push ((a + b) / 2, b)).push (a, (a + b) / 2)
      let found := w.pairs t ((a + b) / 2) num
      if found.isNone && !last then
        match w.turnOf t t.inner a b (from_, to) with
        | some c => out := out'; more := cutting c; anew := true; break
        | none => more := more.push (a, b, (0, 0), #[(byU, middle)])
      let some (l, ways) := found | continue
      -- (What turns too far from how it is in the middle does so less in half the time; so does what comes together with another and
      -- parts from it another way.)
      let got := l.zipIdx.map fun ((p, q), i) =>
        let by_ := fun (deg : Nat) => w.wall t p q (guideOf t ways[i]! deg) moments a b
        ((#[1, 2, 4] : Array Nat).findSome? fun (deg : Nat) => let x := by_ deg; if x.2.2 then some x else none).getD (by_ 8)
      let bent := (Array.range l.size).find? fun (i : Nat) => !got[i]!.2.1
      if !last && got.any (!·.2.2) then
        if let some c := w.turnOf t (ways.flatten) a b (from_, to) then
          out := out'; more := cutting c; anew := true; break
      if let some i := bent then
        if !last then
          more := more.push (a, b, (0, 0), #[bendOf t ways[i]!])
          continue
      else if b - a > 1e-6 && got.any (!·.2.2) then todo := halves; continue
      let sheets := (got.zip l).map fun ((f, _), (p, q)) => (w.parted t p q f a b, f)
      if b - a > 1e-6 && sheets.any (·.1.isNone) then todo := halves; continue
      out := out ++ sheets.flatMap fun (l, f) => (l.getD #[f]).map fun g (_ : Unit) => w.drawn (put g) (some (put (w.wider t f a b)))
  -- (Those that follow one another and ask for the same are one.)
  more := (more.qsort fun x y => x.1 < y.1).foldl (init := #[]) fun l (a, b, cut) =>
    match l.back? with
    | some (c, d, p, cuts) =>
      let one := a - d < 1e-9 && cuts.size = cut.2.size && (cuts.zip cut.2).all fun (x, y) => x.1 == y.1 && (x.2 - y.2).abs < 0.05
      if one then l.pop.push (c, b, p, cuts) else l.push (a, b, cut)
    | none => l.push (a, b, cut)
  return (out, more, moments)

/-- The sheets a face draws, of those that are not buried: halved when it asks to be, so many times at the most. -/
def walls (w : Filling) : Nat → Array (Float × Float × Nat) → Array Float → Tile → Array (Unit → Array Skin)
  | 0, times, at_, t => (w.wallsOf times at_ true t).1
  | deep + 1, times, at_, t =>
    let (l, more, at_) := w.wallsOf times at_ false t
    l ++ more.flatMap fun (a, b, p, cuts) =>
      let parts := if cuts.isEmpty then #[t] else t.cut p cuts (w.shell.size * 1e-11)
      let times := #[(a, b, max 4 (128 * (b - a)).ceil.toUInt64.toNat)]
      if parts.size > 1 || cuts.isEmpty then parts.flatMap (walls w deep times at_) else (w.wallsOf times at_ true t).1

/-- The sheets an edge that stands out draws, of those that are not buried: where the one of its faces goes out and the other in. -/
def ridges (w : Filling) (open_ : Array Bool) (e f : Bound) (s t : Facet) (fwd : Bool) : Array (Unit → Array Skin) := Id.run do
  let size := w.shell.size
  let out := fun (x : Float) =>
    let n := let q := e.num x; s.up q.x q.y
    let m := let q := f.num x; t.up q.x q.y
    let d := e.path.at_ (x + 1e-4) - e.path.at_ (x - 1e-4)
    (n.cross m).dot (if fwd then d.unit else -d.unit)
  let mut l : Array (Unit → Array Skin) := #[]
  let least := sharp size e.long; let rate := w.step * w.n.real
  if (Array.range 17).all fun (i : Nat) => out (i.real / 16) < least then return l
  -- Where either face goes along itself, in order: as two of them pass each other, where it goes along the edge, what is between them is gone
  -- and comes again on the other side.
  let rootsAt := fun (v : Affine) => ((e.roots v).mapIdx (fun (k : Nat) (x : Float) => (true, k, x)) ++
    (f.roots v).mapIdx fun (k : Nat) (x : Float) => (false, k, x)).qsort fun (x y : Bool × Nat × Float) => x.2.2 < y.2.2
  for (a0, b0, many) in stretches open_ do
    let stays := staying (fun (x : Float) => let v := w.goes x; #[e.seen v, f.seen v] ++ (rootsAt v).map fun (c : Bool × Nat × Float) => if c.1 then 1 else 0)
      a0 b0 many
    let moments := stays.map (·.1)
    for (a, b, _) in stays do
      if b - a < 1e-9 then continue
      let v := w.goes ((a + b) / 2)
      let roots := rootsAt v
      let ends : Array (Option (Bool × Nat) × Float) := #[(none, 0.0)] ++ (roots.map fun (x : Bool × Nat × Float) => (some (x.1, x.2.1), x.2.2)) ++ #[(none, 1.0)]
      for i in [1:ends.size] do
        let (p, x) := ends[i - 1]!; let (q, y) := ends[i]!
        let m := (x + y) / 2
        if !(e.out v m * f.out v m < 0) || out m < least then continue
        let tell := fun (c : Option (Bool × Nat)) (z : Float) (v : Affine) => match c with
          | some (true, k) => e.root v k
          | some (false, k) => f.root v k
          | none => z
        let places := fun (time : Float) => let v := w.goes time; (⟨tell p x v, tell q y v, 0⟩ : Pt)
        let mut todo := #[(a, b)]
        for _ in [0:64] do
          let some (a, b) := todo.back? | break
          todo := todo.pop
          -- Each of its two sides by a root of the time: by a place of the edge and when.
          let side := fun (slow : Float × Float) (c : Float → Float) =>
            (slow, tabled (fun (r : Float) => ⟨c (easy slow a b r), 0, 0⟩) (size * held / e.long) 4)
          let on := fun ((slow, l) : (Float × Float) × Table) (r : Float) => (⟨(l.at_ r).x, easy slow a b r, 0⟩ : Pt)
          let c := fun (time : Float) => (places time).x; let d := fun (time : Float) => (places time).y
          let far := rooted (⟨c ·, 0, 0⟩) moments a b; let far' := rooted (⟨d ·, 0, 0⟩) moments a b
          let slow := (min far.1 far'.1, min far.2 far'.2)
          let (first, last) := (side slow c, side slow d)
          -- (One no wider than two borders that are one may be apart is none.)
          let wide := fun (r : Float) => ((on last r).x - (on first r).x).abs * e.long
          if (#[0.07, 0.31, 0.5, 0.69, 0.93] : Array Float).all fun (r : Float) => wide r < 2e-7 * size then continue
          let short := 0.02 * (b - a)
          let mut sheets := #[fun (r z : Float) => (on first r).mix (on last r) z]
          -- (By one root for both sides where but one has it, or where it has some width at that moment, all of it would set out along its
          -- line there. So each has its own, and if both have one there, there are two halves of it.)
          let ends := #[(0.0, far.1, far'.1), (1, far.2, far'.2)].map fun ((r, x, y) : Float × Float × Float) =>
            let x : Bool := x < short; let y : Bool := y < short; (x != y, x && y && wide r > 1e-5 * size)
          if ends.any fun (x, y) => x || y then
            let (first, last) := (side far c, side far' d)
            let line := fun (r z : Float) => (on first r).mix (on last r) z
            let middle := (line 0 0.5).mix (line 1 0.5)
            let put := fun (x y : Float) => amid (fun (z : Float) => line 0 (x + (y - x) * z)) (fun (z : Float) => line 1 (x + (y - x) * z))
            sheets := if ends.any (·.2) then #[put 0 0.5 (on first) middle, put 0.5 1 middle (on last)] else #[put 0 1 (on first) (on last)]
            if b - a > 1e-6 && !sheets.all (fun f => unfolded fun (r z : Float) => let p := f r z; ⟨p.x * e.long, p.y * rate, 0⟩) then
              -- (Near the moment it sets out from: by the root it has gone a third of the way by a tenth of the time.)
              let m := a + (b - a) * (if slow.2 > short then 0.1 else if slow.1 > short then 0.9 else 0.5)
              todo := (todo.push (m, b)).push (a, m); continue
          let put := fun (p : Pt) => w.motion.move p.y (e.path.at_ p.x)
          let (lo, hi) := (Array.range 17).foldl (init := ((1 : Float), (0 : Float))) fun (lo, hi) (i : Nat) =>
            let x := (on first (i.real / 16)).x; let y := (on last (i.real / 16)).x; (min lo (min x y), max hi (max x y))
          for f in sheets do
            l := l.push fun (_ : Unit) => w.drawn (fun (r z : Float) => put (f r z)) (some fun (r z : Float) => put ⟨lo + (hi - lo) * z, a + (b - a) * r, 0⟩)
  return l

/-- Of the body's sheets where it starts, or where it stops, those with a face that has some of it left: where it goes out at the
start, or in at the end, it goes over itself. -/
def ends (w : Filling) (last : Bool) : Array Skin :=
  let t : Float := if last then 1 else 0
  let f := Affine.of (w.motion.move t); let v := w.goes t; let fast := w.step * w.n.real
  let s := w.shell
  let left := (s.bits.map fun ((i, c) : Nat × Patch) => Task.spawn fun _ =>
    let x := s.facets[i]!; let g := (x.up c.u c.v).dot (v.at_ c.p)
    if (if last then -g else g) > 0.3 * fast || w.holds (f.at_ c.p) (0.6 * (c.hi - c.lo).len) then none else some i).filterMap Task.get
  let seen := left.foldl (fun (l : Array Bool) (i : Nat) => l.set! i true) (Array.replicate s.facets.size false)
  ((Array.range s.facets.size).filter (seen[·]!)).map fun (i : Nat) => let k := s.facets[i]!.skin
    (⟨fun (a b : Float) => f.at_ (k.at_ a b), k.form.map f.at_⟩ : Skin)

/-- When each face, and each edge, may draw something that is not buried. -/
def times (w : Filling) : Array (Array Bool) × Array (Array Bool) :=
  let s := w.shell
  let faces := s.facets.map fun (f : Facet) => Task.spawn fun _ => w.openAt (f.quads (s.wide / 48))
  let edges := (Array.range s.pieces.size).map fun (i : Nat) => Task.spawn fun _ => w.openAt (s.quads i)
  (faces.map Task.get, edges.map Task.get)

/-- Of each edge that is open some time, or a face at it is, its parts, each with its numbers on the sheets to both its sides. -/
def parts (w : Filling) (faces edges : Array (Array Bool)) : Array (Array (Table × Table × Table)) :=
  let s := w.shell
  let use := fun ((f, k) : Nat × Nat) => let g := s.facets[f]!; (g.skin, (g.uses[k]!).slot)
  ((Array.range s.pieces.size).map fun (i : Nat) => Task.spawn fun _ =>
    let l := s.sides[i]!; let q := s.pieces[i]!
    if l.size = 2 && (edges[i]!.any id || l.any fun ((f, _) : Nat × Nat) => faces[f]!.any id) then
      (q.runs s.size).map fun (f : Float → Knot) => let x := q.held f (l.map use) s.size; (x[0]!, x[1]!, x[2]!)
    else #[]).map Task.get

/-- All of what some tasks leave to be worked out, each in one of its own. -/
def gathered (l : Array (Task (Array (Unit → Array Skin)))) : Array Skin :=
  ((l.flatMap Task.get).map fun (f : Unit → Array Skin) => Task.spawn f).flatMap Task.get

/-- A face with what is round it. A flat one is told as it lies, however its sheet is: straight on it is straight by its numbers then,
also past the middle of one told by angles, and the seam that has is none. -/
def tileAt (w : Filling) (parts : Array (Array (Table × Table × Table))) (i : Nat) : Tile :=
  let s := w.shell; let f := s.facets[i]!
  let round := (Array.range f.uses.size).flatMap fun (k : Nat) =>
    let j := f.uses[k]!.piece; let l := s.sides[j]!; let first : Bool := l[0]! == (i, k)
    parts[j]!.map fun ((p, a, b) : Table × Table × Table) => (p, if first then a else b, l.all fun ((g, _) : Nat × Nat) => g = i)
  match f.skin.form with
  | .plane .. =>
    let n := (f.skin.normal 0.5 0.5).unit; let o := f.skin.at_ 0.5 0.5
    let x := n.across.unit.smul s.size; let y := n.cross x
    let skin : Skin := ⟨fun (u v : Float) => o + x.smul u + y.smul v, .plane o n⟩
    let num := fun (p : Pt) => let d := (p - o).smul (1 / (s.size * s.size)); (⟨d.dot x, d.dot y, 0⟩ : Pt)
    tileOf skin f.out ((round.filter fun ((_, _, seam) : Table × Table × Bool) => !seam).map fun ((p, _, _) : Table × Table × Bool) =>
      boundOf skin f.out p (p.map num) 0 1)
  | _ => tileOf f.skin f.out (round.map fun ((p, a, _) : Table × Table × Bool) => boundOf f.skin f.out p a 0 1)

/-- The sheets all faces draw. -/
def allWalls (w : Filling) (faces : Array (Array Bool)) (parts : Array (Array (Table × Table × Table))) : Array Skin :=
  gathered <| (Array.range w.shell.facets.size).map fun (i : Nat) => Task.spawn fun _ =>
    if !faces[i]!.any id then #[] else w.walls 8 (stretches faces[i]!) #[] (w.tileAt parts i)

/-- The sheets all edges draw. -/
def allRidges (w : Filling) (edges : Array (Array Bool)) (parts : Array (Array (Table × Table × Table))) : Array Skin :=
  let s := w.shell
  gathered <| (Array.range s.pieces.size).map fun (i : Nat) => Task.spawn fun _ =>
    let l := s.sides[i]!
    if l.size != 2 || !edges[i]!.any id then #[] else
      let f := s.facets[l[0]!.1]!; let g := s.facets[l[1]!.1]!
      parts[i]!.flatMap fun ((p, a, b) : Table × Table × Table) =>
        w.ridges edges[i]! (boundOf f.skin f.out p a 0 1) (boundOf g.skin g.out p b 0 1) f g (f.uses[l[0]!.2]!).fwd

end Filling

/-- The solid a body passes through under a motion that keeps its shape, by the body's own faces and edges. -/
def Motion.fills (m : Motion) (body : Shape) : Except String Shape := do
  let w ← m.filling (← Shell.of (← body.net) body.side)
  let (faces, edges) := w.times
  let parts := w.parts faces edges
  return ⟨w.allWalls faces parts ++ w.allRidges edges parts ++ w.ends false ++ w.ends true, w.side, .over⟩

end LeanKernel.Net
