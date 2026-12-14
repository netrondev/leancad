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
takes to get there. What is told buried is so with room to spare, and only what is left is worked out.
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
  /-- what it lies in, as a ball -/
  c : Pt
  r : Float
deriving Inhabited

/-- The way out of a face. -/
def Facet.up (f : Facet) (u v : Float) : Pt := let n := (f.skin.normal u v).unit; if f.out then n else -n
/-- Whether some numbers are within what is round it, as straight bits. -/
def Facet.has (f : Facet) (u v : Float) : Bool := f.loops.foldl (fun (b : Bool) (l : Array (Float × Float)) => b != within l (u, v)) false

structure Shell where
  pieces : Array Piece
  facets : Array Facet
  /-- of each edge the two faces at it, each with which of its uses that is; none of one that is no edge of a face -/
  sides : Array (Array (Nat × Nat))
  size : Float
  side : Pt → Float
  /-- the faces in small parts, each with its face, and then the edges by the knots they are up to -/
  bits : Array (Nat × Patch)
  rims : Array (Nat × Nat)
  tree : Boxes

/-- What some places lie in, as a ball. -/
def ballOf (l : Array Pt) : Pt × Float :=
  let lo := l.foldl lower l[0]!; let hi := l.foldl upper l[0]!
  let c := (lo + hi).smul 0.5
  (c, l.foldl (fun (r : Float) (p : Pt) => max r (p - c).len) 0)

def facetOf (n : Net) (f : Face) : Facet := Id.run do
  let s := n.skins[f.skin]!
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
  let (c, r) := ballOf pts
  return ⟨s, f.out, uses, f.loops.map (trail n.pieces), segs, whose, 2 * bulge + 1e-9 * n.size, c, r⟩

/-- A face's sheet in small parts, those that are on the face or may be. -/
def Facet.bits (f : Facet) (fine : Float) : Array Patch := Id.run do
  let all := f.loops.flatten
  let in_ := fun (x : Float) => max 0.0 (min 1.0 x)
  let (u0, u1, v0, v1) := all.foldl (init := ((1.0, 0.0, 1.0, 0.0) : Float × Float × Float × Float)) fun (a, b, c, d) (u, v) =>
    (min a u, max b u, min c v, max d v)
  let (wu, wv) := (0.05 * (u1 - u0) + 1e-6, 0.05 * (v1 - v0) + 1e-6)
  let (u0, u1, v0, v1) := (in_ (u0 - wu), in_ (u1 + wu), in_ (v0 - wv), in_ (v1 + wv))
  let s : Skin := ⟨fun (u v : Float) => f.skin.at_ (u0 + (u1 - u0) * u) (v0 + (v1 - v0) * v), .spline⟩
  let g := s.grid fine
  let du := 0.7 * (u1 - u0) / g.nu.real; let dv := 0.7 * (v1 - v0) / g.nv.real
  let mut out : Array Patch := #[]
  for c in g.cells do
    let u := u0 + (u1 - u0) * c.u; let v := v0 + (v1 - v0) * c.v
    let near := f.loops.any fun (l : Array (Float × Float)) => (Array.range l.size).any fun (i : Nat) =>
      let (a, b) := l[i]!; let (x, y) := l[(i + 1) % l.size]!
      min a x ≤ u + du && max a x ≥ u - du && min b y ≤ v + dv && max b y ≥ v - dv
    if near || f.has u v then out := out.push { c with u, v }
  return out

/-- An edge whose places have their numbers on each of its sheets: it is found as where two cross, and may lie on more. -/
def Piece.everywhere (q : Piece) (skins : Array Skin) : Piece :=
  let on := fun (a b : Knot) (t : Float) => (q.on a b t).map fun (k : Knot) =>
    if k.par.size ≥ 2 * q.owners.size then k else
      let near := fun (j : Nat) => a.par[j]! + (b.par[j]! - a.par[j]!) * t
      { k with par := (Array.range q.owners.size).flatMap fun (i : Nat) =>
        let (u, v) := (skins[q.owners[i]!]!).foot k.p (near (2 * i)) (near (2 * i + 1))
        #[u, v] }
  { q with on }

/-- A solid by what bounds it, as it is cut up and its faces found. -/
def Shell.of (n : Net) (side : Pt → Float) : Except String Shell := do
  let n := { n with pieces := n.pieces.map fun (q : Piece) => q.everywhere n.skins }
  -- (A face may bulge out past what is round it: the ball is about its parts.)
  let all := (n.faces.map fun (f : Face) => Task.spawn fun _ => Id.run do
    let f := facetOf n f; let l := f.bits (n.size / 48)
    if l.isEmpty then return (f, l)
    let (c, r) := ballOf (l.flatMap fun (c : Patch) => #[c.lo, c.hi])
    return ({ f with c, r }, l)).map Task.get
  let facets : Array Facet := all.map fun (x : Facet × Array Patch) => x.1
  let mut sides : Array (Array (Nat × Nat)) := Array.replicate n.pieces.size #[]
  for i in [0:facets.size] do
    let l := facets[i]!.uses
    for k in [0:l.size] do sides := sides.modify l[k]!.piece (·.push (i, k))
  for i in [0:sides.size] do
    if sides[i]!.size != 0 && sides[i]!.size != 2 then
      let p := n.pieces[i]!
      throw s!"an edge of {sides[i]!.size} faces, about {repr (p.knots[p.knots.size / 2]!).p}"
  let bits := (all.mapIdx fun (i : Nat) (x : Facet × Array Patch) => x.2.map fun (c : Patch) => (i, c)).flatten
  let rims := (Array.range n.pieces.size).flatMap fun (i : Nat) => if sides[i]!.isEmpty then #[] else
    (Array.range (n.pieces[i]!.knots.size - 1)).map fun (k : Nat) => (i, k + 1)
  let boxes := (bits.map fun ((_, c) : Nat × Patch) => (c.lo, c.hi)) ++ rims.map fun ((i, k) : Nat × Nat) =>
    let l := n.pieces[i]!.knots; let a := l[k - 1]!; let b := l[k]!
    let r := (cubic a b 0.5 - a.p.mix b.p 0.5).len * 2 + 1e-9 * n.size; let g : Pt := ⟨r, r, r⟩
    (lower a.p b.p - g, upper a.p b.p + g)
  return ⟨n.pieces, facets, sides, n.size, side, bits, rims, .of boxes⟩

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

/-- The nearest of some boxes' things, and how far that is: each told by how far it is, if less than so much. -/
def nearestOf (p : Pt) (far : Nat → Float → Float) : Boxes → Float × Nat → Float × Nat
  | .few l, best => l.foldl (fun (b : Float × Nat) (x : Nat × Pt × Pt) =>
      if offBox x.2.1 x.2.2 p ≥ b.1 then b else let d := far x.1 b.1; if d < b.1 then (d, x.1) else b) best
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

/-- Whether a place of a face's sheet is on the face: by the straight bits round it, and near those by the edge itself. -/
def Shell.holds (s : Shell) (f : Facet) (p : Pt) (u v : Float) : Bool :=
  let (d, i) := nearSeg f.segs p f.whose.size 0 1e300 0
  if d > f.bulge * f.bulge then f.has u v else
    let (j, k) := f.whose[i]!
    let e := f.uses[j]!; let q := s.pieces[e.piece]!
    let (x, t) := q.footOn k p s.size
    if (k = 1 && t ≤ 0) || (k + 1 = q.knots.size && t ≥ 1) then f.has u v else
      let n := f.up x.par[2 * e.slot]! x.par[2 * e.slot + 1]!
      (p - x.p).dot (n.cross (if e.fwd then x.way else -x.way)) ≥ 0

/-- How far a place is from a solid's boundary, below zero within: by the nearest place there is, of a face or an edge. -/
def Shell.off (s : Shell) (p : Pt) : Float :=
  let foot := fun (i : Nat) => let (j, c) := s.bits[i]!; let f := s.facets[j]!
    let (u, v) := f.skin.foot p c.u c.v; (f, u, v, f.skin.at_ u v)
  let (d, i) := nearestOf p (fun (i : Nat) (best : Float) =>
    if s.bound p i ≥ best then best else
      if i < s.bits.size then
        let (f, u, v, q) := foot i
        let d := (q - p).len
        if d < best && s.holds f q u v then d else best
      else
        let (j, k) := s.rims[i - s.bits.size]!
        ((s.pieces[j]!.footOn k p s.size).1.p - p).len) s.tree (1e300, 0)
  if i < s.bits.size then
    let (f, u, v, q) := foot i
    if (p - q).dot (f.up u v) < 0 then -d else d
  else
    let (j, k) := s.rims[i - s.bits.size]!
    let q := s.pieces[j]!; let (x, t) := q.footOn k p s.size
    let l := s.sides[j]!
    -- (At a corner more than two faces meet.)
    if (k = 1 && t ≤ 0) || (k + 1 = q.knots.size && t ≥ 1) || l.size != 2 then (if s.side p < 0 then -d else d) else
      let up := fun ((a, b) : Nat × Nat) => let f := s.facets[a]!; let e := f.uses[b]!
        (f.up x.par[2 * e.slot]! x.par[2 * e.slot + 1]!, if e.fwd then x.way else -x.way)
      let (n, w) := up l[0]!; let (m, _) := up l[1]!
      let g := (p - x.p).dot n; let h := (p - x.p).dot m
      -- (Out of one that stands out is past either face, of a hollow one past both.)
      if (if (n.cross m).dot w > 0 then max g h else min g h) < 0 then -d else d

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

def Shell.depths (s : Shell) : Depths :=
  let l := s.bits.map fun ((_, c) : Nat × Patch) => c
  let h := s.size / 96; let g : Pt := ⟨2.137 * h, 2.251 * h, 2.193 * h⟩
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
        let d := Boxes.nearest p (s.bound p) s.tree 1e300
        -- (On one side with the place before it, if no part of the boundary can lie between the two.)
        if was + d ≤ h then in_ := s.side p < 0
        was := d
        out := out.push (if in_ then -d else d)
    return out
  ⟨lo, lo + ⟨(nx - 1).real * h, (ny - 1).real * h, (nz - 1).real * h⟩, h, nx, ny, nz, ⟨rows.flatMap Task.get⟩⟩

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
  /-- how the body's places go, in its own directions: that at the origin, and what is more 64 along each way -/
  flow : Array Table

def Motion.filling (m : Motion) (shell : Shell) : Except String Filling := do
  let depths := shell.depths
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
  return ⟨shell, depths, m, n, back, rate / n.real, flow⟩

namespace Filling

/-- How its places go at a moment, as it sees them. -/
def goes (w : Filling) (t : Float) : Affine :=
  ⟨w.flow[0]!.at_ t, (w.flow[1]!.at_ t).smul (1 / 64), (w.flow[2]!.at_ t).smul (1 / 64), (w.flow[3]!.at_ t).smul (1 / 64)⟩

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

/-- Below zero where the body is at some moment. -/
def side (w : Filling) (p : Pt) : Float := Id.run do
  let mut i := 0
  for _ in [0:w.n + 1] do
    i := w.doubt p (w.n + 1) i
    if i > w.n then break
    let mut j := i
    for _ in [0:w.n] do
      let d := w.rough p j
      if d < 0 then return d
      if j < w.n && w.rough p (j + 1) ≤ 0.51 * w.step then j := j + 1 else break
    -- About those, by how far it truly is.
    let a := max 0 ((i.real - 0.51) / w.n.real); let b := min 1 ((j.real + 0.51) / w.n.real)
    let d := least (fun (s : Float) => w.shell.off (w.motion.back (a + (b - a) * s) p)) (w.step * w.n.real * (b - a)) (j - i + 1)
    if d < 0 then return d
    i := j + 1
  -- (How far off is not told.)
  return 1e-9 * w.shell.size

end Filling

/-! ### What is round a part of a face -/

/-- A stretch of what is round a part of a face: where, and its numbers on the sheet, from one number of those two to another;
seventeen places evenly along it, and the way out of the face there. -/
structure Bound where
  path : Table
  nums : Table
  a : Float
  b : Float
  pts : Array Pt
  ups : Array Pt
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
deriving Inhabited

def upOf (s : Skin) (out : Bool) (u v : Float) : Pt := let n := (s.normal u v).unit; if out then n else -n

def boundOf (s : Skin) (out : Bool) (path nums : Table) (a b : Float) : Bound :=
  let l := (Array.range 17).map fun (i : Nat) => a + (b - a) * i.real / 16
  ⟨path, nums, a, b, l.map path.at_, l.map fun (x : Float) => let q := nums.at_ x; upOf s out q.x q.y⟩

def Bound.num (e : Bound) (x : Float) : Pt := e.nums.at_ (e.a + (e.b - e.a) * x)

/-- Whether some numbers are within it: what is round it as straight bits, in no order. -/
def Tile.has (t : Tile) (u v : Float) : Bool :=
  t.bounds.foldl (init := false) fun (odd : Bool) (e : Bound) => (Array.range 16).foldl (init := odd) fun (odd : Bool) (i : Nat) =>
    let a := e.num (i.real / 16); let b := e.num ((i + 1).real / 16)
    if (a.y > v : Bool) != (b.y > v : Bool) && u < a.x + (v - a.y) / (b.y - a.y) * (b.x - a.x) then !odd else odd

def tileOf (s : Skin) (out : Bool) (bounds : Array Bound) : Tile :=
  let l := bounds.flatMap fun (e : Bound) => #[0.0, 0.25, 0.5, 0.75, 1.0].map e.num
  let lo := l.foldl lower l[0]!; let hi := l.foldl upper l[0]!
  let t : Tile := ⟨s, out, bounds, #[], 1, 1⟩
  let inner := (Array.range 49).filterMap fun (i : Nat) =>
    let u := lo.x + (hi.x - lo.x) * ((i / 7).real + 0.47) / 7; let v := lo.y + (hi.y - lo.y) * ((i % 7).real + 0.53) / 7
    if t.has u v then some (u, v) else none
  let (a, b) := s.rates ((lo.x + hi.x) / 2) ((lo.y + hi.y) / 2)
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

/-- An edge in parts that each go evenly along the line between their ends, with its numbers on the sheets of two of its uses:
cut where it has turned far from the way it set out. -/
def Piece.evenly (q : Piece) (slots : Nat × Nat) (tol : Float) : Array (Table × Table × Table) := Id.run do
  let l := q.knots
  let mut out := #[]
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
    let at_ := fun (t : Float) => Id.run do
      if t ≤ 0 then return part[0]!
      if t ≥ 1 then return part.back!
      let c := t * len
      let k := Id.run do
        for k in [1:part.size] do if far[k]! ≥ c then return k
        return part.size - 1
      let x := part[k - 1]!; let y := part[k]!
      let mut a := 0.0; let mut b := 1.0; let mut fa := far[k - 1]! - c; let mut fb := far[k]! - c
      let mut best := x
      for _ in [0:12] do
        let m := max a (min b (a - fa * (b - a) / (fb - fa)))
        let some z := q.on x y m | break
        best := z
        let g := (z.p - o).dot d - c
        if g.abs < 0.01 * tol then break
        -- (The end that stays counts for half, or it would be come to from one side only.)
        if g < 0 then a := m; fa := g; fb := fb * 0.5 else b := m; fb := g; fa := fa * 0.5
      return best
    let (m, n) := slots
    let all := tabledAll (fun (t : Float) => let k := at_ t
      #[k.p, ⟨k.par[2 * m]!, k.par[2 * m + 1]!, 0⟩, ⟨k.par[2 * n]!, k.par[2 * n + 1]!, 0⟩]) #[tol, 1e-9, 1e-9]
    out := out.push (all[0]!, all[1]!, all[2]!)
    i := j
  return out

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

/-- How fast a face goes out, at a place of what is round it. -/
def Bound.out (e : Bound) (t : Tile) (w : Affine) (x : Float) : Float :=
  let q := e.num x; (upOf t.skin t.out q.x q.y).dot (w.at_ (t.skin.at_ q.x q.y))

/-- The stretches of it with one place each where the face goes along itself: where its way changes side from one of the
places to the next, and where between two it may do so and back. -/
def Bound.spans (e : Bound) (t : Tile) (w : Affine) : Array (Float × Float) := Id.run do
  let l := (Array.range 17).map fun (i : Nat) => (e.ups[i]!).dot (w.at_ e.pts[i]!)
  let mut out := #[]
  for i in [0:16] do
    let a := l[i]!; let b := l[i + 1]!
    if (a ≥ 0 : Bool) != (b ≥ 0 : Bool) then out := out.push (i.real / 16, (i + 1).real / 16); continue
    -- The lowest on the way to that side, by this place and the one before: between that and the next.
    if i = 0 then continue
    let z := l[i - 1]!
    if (z ≥ 0 : Bool) != (a ≥ 0 : Bool) || a.abs > z.abs || a.abs > b.abs then continue
    let bend := z + b - 2 * a; let low := a - (b - z) * (b - z) / (8 * bend)
    if low * a > 0 && low.abs > 0.3 * a.abs then continue
    let s : Float := if a ≥ 0 then 1 else -1
    let mut x := (i - 1).real / 16; let mut y := (i + 1).real / 16
    for _ in [0:40] do
      let p := x + (y - x) * 0.382; let q := x + (y - x) * 0.618
      let f := s * e.out t w p; let g := s * e.out t w q
      if f < 0 then x := p; y := p; break
      if g < 0 then x := q; y := q; break
      if f < g then y := q else x := p
    if x == y then out := (out.push ((i - 1).real / 16, x)).push (x, (i + 1).real / 16)
  return out.qsort fun (a b : Float × Float) => a.1 < b.1

/-- The `k`th of those places. (One that is just gone is at the end it went past.) -/
def Bound.root (e : Bound) (t : Tile) (w : Affine) (k : Nat) : Float :=
  match (e.spans t w)[k]? with
  | some (a, b) => zeroIn (e.out t w) a b
  | none => if (e.out t w 0).abs < (e.out t w 1).abs then 0 else 1

/-- What is told by some numbers, over the stretches of time on which it stays as it is. -/
def staying (f : Float → Array Nat) (n : Nat) : Array (Float × Float × Array Nat) := Id.run do
  let mut out := #[]
  let mut from_ := 0.0; let mut at_ := 0.0; let mut now := f 0
  for i in [0:n] do
    -- (At no round numbers, as things often happen at those.)
    let b := if i + 1 = n then 1.0 else ((i + 1).real + 0.1237) / n.real
    let mut todo := #[(b, f b)]
    for _ in [0:600] do
      let some (b, l) := todo.back? | break
      if l == now then at_ := b; todo := todo.pop
      else if b - at_ < 1e-13 then
        out := out.push (from_, at_, now); from_ := b; at_ := b; now := l; todo := todo.pop
      else let m := (at_ + b) / 2; todo := todo.push (m, f m)
  return out.push (from_, 1, now)

/-- From one moment to another by a number from 0 to 1, slow at both: what begins or ends there does so by the root of the time. -/
def easy (a b s : Float) : Float := let x := (0.5 * pi * s).sin; a + (b - a) * x * x

namespace Filling

/-- Of a ball of the body the times it is not buried for sure, as parts of some even steps. -/
def open_ (w : Filling) (c : Pt) (r : Float) : Array Bool :=
  let n := 128
  (Array.range n).map fun (i : Nat) => !w.holds (w.motion.move ((i.real + 0.5) / n.real) c) (r + 0.5 * w.step * w.n.real / n.real)

/-- What of a stretch of time is open, in as many stretches. -/
def openIn (l : Array Bool) (a b : Float) : Array (Float × Float) := Id.run do
  let n := l.size.real
  let mut out : Array (Float × Float) := #[]
  for i in [0:l.size] do
    let x := max a (i.real / n); let y := min b ((i + 1).real / n)
    if !l[i]! || y - x < 1e-9 then continue
    match out.back? with
    | some (c, d) => if d == x then out := out.pop.push (c, y) else out := out.push (x, y)
    | none => out := out.push (x, y)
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

/-- Whether a face that goes along itself at a place is turned in by that, so that the body goes over it there just before and
just after: how far the place is off the face, at either, over the square of the time. -/
def foldsIn (w : Filling) (t : Tile) (time u v : Float) : Float :=
  let p := w.motion.move time (t.skin.at_ u v)
  let h := 2e-3
  let off := fun (h : Float) => let q := w.motion.back (time + h) p
    let (a, b) := t.skin.foot q u v; (q - t.skin.at_ a b).dot (upOf t.skin t.out a b)
  (off h + off (-h)) / (h * h)

/-- Whether all that is drawn by a part of a face is turned in so: by more than it changes from one place of it to another. -/
def turnsIn (w : Filling) (t : Tile) (f : Float → Float → Float × Float × Float) : Bool :=
  let l := (#[(0.03, 0.04), (0.04, 0.5), (0.03, 0.96), (0.5, 0.04), (0.5, 0.5), (0.5, 0.96), (0.97, 0.04), (0.96, 0.5), (0.97, 0.96)] : Array (Float × Float)).map
    fun ((s, r) : Float × Float) => let (u, v, time) := f s r; w.foldsIn t time u v
  let hi := l.foldl max l[0]!; let lo := l.foldl min l[0]!
  hi < 0 && hi < lo - hi

/-- Where a face goes along itself at a moment from one place on what is round it, it comes to another: followed from there by
small steps, and the nearest to where it leaves. -/
def across (w : Filling) (t : Tile) (time : Float) (ends : Array (Float × Float)) (i : Nat) : Nat := Id.run do
  let v := w.goes time
  let g := fun (x y : Float) => (upOf t.skin t.out x y).dot (v.at_ (t.skin.at_ x y))
  let (x0, y0) := ends[i]!
  let far := fun (x y a b : Float) => ((x - a) * t.wide).abs + ((y - b) * t.high).abs
  let long := ends.foldl (fun (m : Float) ((a, b) : Float × Float) => max m (far x0 y0 a b)) 0
  let step := long / 40
  let mut x := x0; let mut y := y0; let mut dx := 0.0; let mut dy := 0.0
  for k in [0:400] do
    let h := 1e-5
    -- (Both in lengths on the sheet.)
    let gx := (g (x + h) y - g (x - h) y) / (2 * h * t.wide); let gy := (g x (y + h) - g x (y - h)) / (2 * h * t.high)
    let l := (gx * gx + gy * gy).sqrt + 1e-300
    let mut ex := -gy / l; let mut ey := gx / l
    -- (In from where it begins, and on as it went.)
    let turn : Bool := if k = 0 then !t.has (x + 0.1 * step * ex / t.wide) (y + 0.1 * step * ey / t.high) else ex * dx + ey * dy < 0
    if turn then
      ex := -ex
      ey := -ey
    dx := ex; dy := ey
    x := x + step * ex / t.wide; y := y + step * ey / t.high
    let off := g x y
    x := x - off * gx / (l * l * t.wide); y := y - off * gy / (l * l * t.high)
    if k > 0 && !t.has x y then break
  let mut best := i; let mut least := 1e300
  for j in [0:ends.size] do
    let (a, b) := ends[j]!
    if j != i && far x y a b < least then least := far x y a b; best := j
  return best

/-- Which of a tile's places on what is round it go together at a moment, each once: each by which stretch it is on and which of
its places there. None if they do not go two and two. -/
def pairs (w : Filling) (t : Tile) (time : Float) (num : Array Nat) : Option (Array ((Nat × Nat) × (Nat × Nat))) := do
  let l : Array (Nat × Nat) := (Array.range num.size).flatMap fun (i : Nat) => (Array.range num[i]!).map fun (k : Nat) => (i, k)
  if l.size = 2 then return #[(l[0]!, l[1]!)]
  guard (l.size % 2 = 0)
  let v := w.goes time
  let ends := l.map fun ((i, k) : Nat × Nat) => let e := t.bounds[i]!; let q := e.num (e.root t v k); (q.x, q.y)
  let to := (Array.range l.size).map fun (i : Nat) => w.across t time ends i
  guard ((Array.range l.size).all fun (i : Nat) => to[i]! != i && to[to[i]!]! = i)
  return (Array.range l.size).filterMap fun (i : Nat) => if i < to[i]! then some (l[i]!, l[to[i]!]!) else none

/-- What a part of a face draws from one moment to another between two places on what is round it. None if the way from the one
to the other turns too far from straight. -/
def wall (w : Filling) (t : Tile) (p q : Nat × Nat) (a b : Float) : Option (Float → Float → Float × Float × Float) :=
  let e := t.bounds[p.1]!; let f := t.bounds[q.1]!
  let ends := tabled (fun (s : Float) => let v := w.goes (easy a b s); (⟨e.root t v p.2, f.root t v q.2, 0⟩ : Pt)) 1e-9
  let at_ := fun (s r : Float) =>
    let time := easy a b s; let v := w.goes time
    let g := fun (x y : Float) => (upOf t.skin t.out x y).dot (v.at_ (t.skin.at_ x y))
    let z := ends.at_ s
    let m := e.num z.x; let n := f.num z.y
    if r == 0 then ((m.x, m.y, time), true) else if r == 1 then ((n.x, n.y, time), true) else
      let c := m.mix n r
      -- (Square to the straight way on the sheet, as long as that.)
      let dx := -(n.y - m.y) * t.high / t.wide; let dy := (n.x - m.x) * t.wide / t.high
      Id.run do
        let mut x := 0.0; let mut y := 1e-4; let mut fx := g c.x c.y; let mut fy := g (c.x + y * dx) (c.y + y * dy)
        for _ in [0:14] do
          if fx == fy then break
          let z := max (y - 0.3) (min (y + 0.3) (y - fy * (y - x) / (fy - fx)))
          if !z.isFinite then return ((c.x, c.y, time), false)
          x := y; fx := fy; y := z; fy := g (c.x + y * dx) (c.y + y * dy)
          if (y - x).abs < 1e-12 then break
        return ((c.x + y * dx, c.y + y * dy, time), y.abs < 0.8 && (y - x).abs < 1e-6)
  let good := (#[0.04, 0.3, 0.5, 0.7, 0.96] : Array Float).all fun (s : Float) =>
    -- (Over as much as it goes on from one place to the next it is to turn aside no more.)
    let l := (Array.range 9).map fun (i : Nat) => at_ s (i.real / 8)
    let dist := fun (x y : (Float × Float × Float) × Bool) => ((x.1.1 - y.1.1) * t.wide).abs + ((x.1.2.1 - y.1.2.1) * t.high).abs
    l.all (fun x => x.2) && (Array.range 8).all fun (i : Nat) => dist l[i]! l[i + 1]! ≤ 0.6 * dist l[0]! l[8]! + 1e-7 * w.shell.size
  if good then some fun (s r : Float) => (at_ s r).1 else none

/-- The sheets a part of a face draws, of those that are not buried; or, where the way across it is none to go by, or one goes
round within it, by which of its sheet's numbers it is to be halved, and where: but if it is the `last`. -/
def wallsOf (w : Filling) (open_ : Array Bool) (last : Bool) (t : Tile) : Array Skin × Option (Bool × Float) := Id.run do
  let l := t.bounds.flatMap fun (e : Bound) => #[e.num 0, e.num 0.5, e.num 1]
  let lo := l.foldl lower l[0]!; let hi := l.foldl upper l[0]!
  let byU : Bool := (hi.x - lo.x) * t.wide > (hi.y - lo.y) * t.high
  let middle := if byU then (lo.x + hi.x) / 2 else (lo.y + hi.y) / 2
  let mut out : Array Skin := #[]
  for (a0, b0, num) in staying (fun (x : Float) => let v := w.goes x; t.bounds.map fun (e : Bound) => (e.spans t v).size) 128 do
    let sum := num.foldl (· + ·) 0
    if sum % 2 = 1 then continue
    for (a, b) in openIn open_ a0 b0 do
      if sum = 0 then
        -- (One that goes round within it comes to nothing round it.)
        if last then continue
        for i in [0:4] do
          let v := w.goes (a + (b - a) * (i.real + 0.5) / 4)
          let e := t.bounds[0]!; let up : Bool := (e.ups[5]!).dot (v.at_ e.pts[5]!) ≥ 0
          let other := t.inner.find? fun ((x, y) : Float × Float) =>
            ((upOf t.skin t.out x y).dot (v.at_ (t.skin.at_ x y)) ≥ 0 : Bool) != up
          if let some (x, y) := other then return (#[], some (byU, if byU then x else y))
        continue
      let mut todo := #[(a, b)]
      for _ in [0:64] do
        let some (a, b) := todo.back? | break
        todo := todo.pop
        let told := fun (s : Float) => w.pairs t (easy a b s) num
        let got := told 0.5
        if got.isNone && !last then return (#[], some (byU, middle))
        let some l := got | continue
        -- (Where two come together and part another way there is a moment for that.)
        if sum > 2 && b - a > 1e-6 && !(told 0.03 == some l && told 0.97 == some l) then
          todo := (todo.push ((a + b) / 2, b)).push (a, (a + b) / 2)
          continue
        for (p, q) in l do
          match w.wall t p q a b with
          | none => if !last then return (#[], some (byU, middle))
          | some f =>
            let at_ := fun (s r : Float) => let (u, v, time) := f s r; w.motion.move time (t.skin.at_ u v)
            if (a > 0.01 && b < 0.99 && w.turnsIn t f) || w.buries at_ 3 0 1 0 1 then continue
            out := out ++ netted at_ (w.shell.size * held)
  return (out, none)

/-- The sheets a face draws, of those that are not buried: halved as it asks to be, so many times at the most. -/
def walls (w : Filling) (open_ : Array Bool) : Nat → Tile → Array Skin
  | 0, t => (w.wallsOf open_ true t).1
  | deep + 1, t => match w.wallsOf open_ false t with
    | (l, none) => l
    | (_, some (byU, x)) =>
      let halves := t.halved byU x (w.shell.size * 1e-11)
      if halves.size = 2 then halves.flatMap fun (h : Tile) => walls w open_ deep h else (w.wallsOf open_ true t).1

/-- The sheets an edge that stands out draws, of those that are not buried: where the one of its faces goes out and the other in. -/
def ridges (w : Filling) (open_ : Array Bool) (e f : Bound) (s t : Tile) (fwd : Bool) : Array Skin := Id.run do
  let size := w.shell.size
  let out := fun (x : Float) =>
    let n := let q := e.num x; upOf s.skin s.out q.x q.y
    let m := let q := f.num x; upOf t.skin t.out q.x q.y
    let d := e.path.at_ (x + 1e-4) - e.path.at_ (x - 1e-4)
    (n.cross m).dot (if fwd then d.unit else -d.unit)
  let mut l : Array Skin := #[]
  if (Array.range 17).all fun (i : Nat) => out (i.real / 16) < 1e-9 then return l
  for (a, b, num) in staying (fun (x : Float) => let v := w.goes x; #[(e.spans s v).size, (f.spans t v).size]) 128 do
    for (a, b) in openIn open_ a b do
      let v := w.goes ((a + b) / 2)
      let roots := ((Array.range num[0]!).map fun (k : Nat) => (true, k, e.root s v k)) ++ (Array.range num[1]!).map fun (k : Nat) => (false, k, f.root t v k)
      let roots := roots.qsort fun (x y : Bool × Nat × Float) => x.2.2 < y.2.2
      let ends : Array (Option (Bool × Nat) × Float) := #[(none, 0.0)] ++ (roots.map fun (x : Bool × Nat × Float) => (some (x.1, x.2.1), x.2.2)) ++ #[(none, 1.0)]
      for i in [1:ends.size] do
        let (p, x) := ends[i - 1]!; let (q, y) := ends[i]!
        let m := (x + y) / 2
        if !(e.out s v m * f.out t v m < 0) || out m < 1e-9 then continue
        let tell := fun (c : Option (Bool × Nat)) (z : Float) (v : Affine) => match c with
          | some (true, k) => e.root s v k
          | some (false, k) => f.root t v k
          | none => z
        let both := tabled (fun (r : Float) => let v := w.goes (easy a b r); (⟨tell p x v, tell q y v, 0⟩ : Pt)) 1e-9
        let at_ := fun (r z : Float) => let c := both.at_ r; w.motion.move (easy a b r) (e.path.at_ (c.x + (c.y - c.x) * z))
        -- (One no wider than two borders that are one may be apart is none.)
        if (Array.range 17).all fun (i : Nat) => let r := i.real / 16; (at_ r 1 - at_ r 0).len < 2e-7 * size then continue
        if w.buries at_ 3 0 1 0 1 then continue
        l := l ++ netted at_ (size * held)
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

/-- When each face, and each edge that is one of a face, is open. -/
def times (w : Filling) : Array (Array Bool) × Array (Array Bool) :=
  let s := w.shell
  let faces := s.facets.map fun (f : Facet) => Task.spawn fun _ => w.open_ f.c f.r
  let edges := (Array.range s.pieces.size).map fun (i : Nat) => Task.spawn fun _ =>
    if s.sides[i]!.isEmpty then #[] else
      let (c, r) := ballOf (s.pieces[i]!.knots.map fun (k : Knot) => k.p); w.open_ c (r * 1.05)
  (faces.map Task.get, edges.map Task.get)

/-- Of each edge that is open some time, or a face at it is, its parts, each with its numbers on the sheets to both its sides. -/
def parts (w : Filling) (faces edges : Array (Array Bool)) : Array (Array (Table × Table × Table)) :=
  let s := w.shell
  let slot := fun ((f, k) : Nat × Nat) => (s.facets[f]!.uses[k]!).slot
  ((Array.range s.pieces.size).map fun (i : Nat) => Task.spawn fun _ =>
    let l := s.sides[i]!
    if l.size = 2 && (edges[i]!.any id || l.any fun ((f, _) : Nat × Nat) => faces[f]!.any id) then
      s.pieces[i]!.evenly (slot l[0]!, slot l[1]!) (s.size * held)
    else #[]).map Task.get

/-- The sheets all faces draw. -/
def allWalls (w : Filling) (faces : Array (Array Bool)) (parts : Array (Array (Table × Table × Table))) : Array Skin :=
  let s := w.shell
  ((Array.range s.facets.size).map fun (i : Nat) => Task.spawn fun _ =>
    let f := s.facets[i]!
    if !faces[i]!.any id then #[] else
      walls w faces[i]! 4 (tileOf f.skin f.out ((Array.range f.uses.size).flatMap fun (k : Nat) =>
        let j := f.uses[k]!.piece; let first : Bool := (s.sides[j]!)[0]! == (i, k)
        parts[j]!.map fun ((p, a, b) : Table × Table × Table) => boundOf f.skin f.out p (if first then a else b) 0 1))).flatMap Task.get

/-- The sheets all edges draw. -/
def allRidges (w : Filling) (edges : Array (Array Bool)) (parts : Array (Array (Table × Table × Table))) : Array Skin :=
  let s := w.shell
  ((Array.range s.pieces.size).map fun (i : Nat) => Task.spawn fun _ =>
    let l := s.sides[i]!
    if l.size != 2 || !edges[i]!.any id then #[] else
      let f := s.facets[l[0]!.1]!; let g := s.facets[l[1]!.1]!
      let plain := fun (f : Facet) => (⟨f.skin, f.out, #[], #[], 1, 1⟩ : Tile)
      parts[i]!.flatMap fun ((p, a, b) : Table × Table × Table) =>
        w.ridges edges[i]! (boundOf f.skin f.out p a 0 1) (boundOf g.skin g.out p b 0 1) (plain f) (plain g) (f.uses[l[0]!.2]!).fwd).flatMap Task.get

end Filling

/-- The solid a body passes through under a motion that keeps its shape, by the body's own faces and edges. -/
def Motion.fills (m : Motion) (body : Shape) : Except String Shape := do
  let w ← m.filling (← Shell.of (← body.net) body.side)
  let (faces, edges) := w.times
  let parts := w.parts faces edges
  return ⟨w.allWalls faces parts ++ w.allRidges edges parts ++ w.ends false ++ w.ends true, w.side, .over⟩

end LeanKernel.Net
