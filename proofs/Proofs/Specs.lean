import LeanKernel
import Proofs.Bounds
import Proofs.Closed
import Proofs.Fillet

/-!
# What each operation must do

In this file we state, for each operation of the kernel, what its result must be, in terms of point sets in space and
nothing of how the kernel computes it. Together these statements are the definition of a correct kernel: an
optimization that changes what an operation gives breaks the proof of its statement, and does not build.

Each statement is a `Prop`, not yet a theorem. One is proved by a theorem of that type, named after it with `_holds`,
such as `theorem Spec.block_holds : Spec.block`. A statement with no such theorem is a goal, so that the axiom check
still means that everything stated as a theorem is proved.

The kernel's operations are partial: where one refuses, nothing is claimed. So each statement reads "if the operation
gives a solid, it is this one". Inputs are taken where their numbers are fit (`Solid.Fit`, `V3.Fit`): no square root of
a negative number.

The operations follow a small vocabulary of commands, as in modelling languages made for agents: primitives, profiles,
Booleans, placement, offsets, edge and face features, and queries.

## Primitives

* `Spec.block`, `Spec.ball`, `Spec.cylinder`, `Spec.frustum`, `Spec.ring`.

## Profiles

* `Spec.extrudePath`: an outline of lines, arcs and conics, extruded.
* `Spec.revolvePath`: such an outline in `(ρ, z)`, turned a full turn about the z axis.

## Booleans

A recipe's point set is the union, intersection or difference of its parts' (`Solid.body`), by definition. So
union, cut and intersect have no statement of their own: what they must do is what the queries below must do on any
recipe, and so on every Boolean.

## Placement

* `Spec.placed`: moved, turned, mirrored and scaled solids are the images of the solid.

## Offsets

* `Spec.grown`: the points within `t` of the solid.
* `Spec.hollowed`: shell; the points of the solid within `t` of its faces but those left open.
* `Spec.wrapped`: the points outside the solid within `t` of its faces but those left open.

## Features

These are first stated where the answer has one meaning that everyone agrees on: a straight edge between two flat
faces, and a convex solid of flat faces. How a round or a bevel ends where it meets other faces is not stated yet.

* `Spec.filleted`: along a straight edge between two flat faces, what a rolling ball leaves.
* `Spec.bevelled`: along a straight edge between two flat faces, the cut through the two lines at the distances given.
* `Spec.chamferAll`: a convex solid with every edge cut back by the same distance along both faces, the corners left
  as the cuts meet (issue #1's mitred chamfer).
* `Spec.drafted`: the chosen faces of a convex solid of flat faces, tilted about where they cross a plane.

## Angles

* `Spec.rooted`: the exact cosine and sine that `rooted` gives an angle in degrees are its cosine and sine.

## Queries

* `Spec.volume`: the volume reported is the volume of the solid's point set.
* `Spec.area`: the area reported is the area of the solid's boundary.

## Not stated yet

* The faces and edges of `Brep.make`: that its faces are exactly the boundary of the point set. This needs a meaning
  for the region that a face's loops enclose on a curved surface.
* Rounds and bevels on curved faces, where they end, and where they meet at a corner.
* Lofts, sweeps and threads.
* A STEP file written and read back is the same solid.

## Tags

specification, correctness, CSG, B-rep
-/

open MeasureTheory Set

namespace LeanKernel.Spec

/-! ### Points, in space and in the plane -/

/-- A point of the kernel as a point of space. -/
noncomputable def pt (p : P3) : R3 := ![p.x.val, p.y.val, p.z.val]

/-- A point of the kernel's plane. -/
noncomputable def pt2 (p : Solid.P2) : ℝ × ℝ := (p.1.val, p.2.val)

def dot (x y : R3) : ℝ := ∑ i, x i * y i

def cross (x y : R3) : R3 := ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

/-- The square of the distance between two points. -/
def dist2 (x y : R3) : ℝ := ∑ i, (x i - y i) ^ 2

/-- Space with the distance of the Euclidean norm, in which rounds and areas are measured. -/
noncomputable def euclid (x : R3) : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm x

/-- The points of space within `t` of a set. -/
def near (t : ℝ) (K : Set R3) : Set R3 := {x | ∃ y ∈ K, dist2 x y ≤ t ^ 2}

/-! ### Primitives -/

/-- `block lo hi` is the points between the two corners, its faces included. -/
def block : Prop := ∀ lo hi : P3, lo.Fit → hi.Fit → lo.x.val ≤ hi.x.val → lo.y.val ≤ hi.y.val → lo.z.val ≤ hi.z.val →
  (Solid.block lo hi).body = {x | ∀ i, pt lo i ≤ x i ∧ x i ≤ pt hi i}

/-- `ball c r` is the points at most `r` from `c`. -/
def ball : Prop := ∀ (c : P3) (r : Surd), c.Fit → r.Fit → (Solid.ball c r).no = none →
  (Solid.ball c r).body = {x | dist2 x (pt c) ≤ r.val ^ 2}

/-- `frustum p q r s` is the points whose foot on the line from `p` to `q` lies between them, at a fraction `t` of the
way, and that are at most `r + t (s - r)` from that foot. -/
def frustum : Prop := ∀ (p q : P3) (r s : Surd), p.Fit → q.Fit → r.Fit → s.Fit → 0 ≤ r.val → 0 ≤ s.val →
  (Solid.frustum p q r s).no = none →
  (Solid.frustum p q r s).body = {x | ∃ t ∈ Icc (0 : ℝ) 1,
    dot (x - pt p - t • (pt q - pt p)) (pt q - pt p) = 0 ∧
    dist2 x (pt p + t • (pt q - pt p)) ≤ (r.val + t * (s.val - r.val)) ^ 2}

/-- `cylinder p q r` is the frustum of one radius. -/
def cylinder : Prop := ∀ (p q : P3) (r : Surd), p.Fit → q.Fit → r.Fit → (Solid.cylinder p q r).no = none →
  (Solid.cylinder p q r).body = {x | ∃ t ∈ Icc (0 : ℝ) 1,
    dot (x - pt p - t • (pt q - pt p)) (pt q - pt p) = 0 ∧ dist2 x (pt p + t • (pt q - pt p)) ≤ r.val ^ 2}

/-- `ring c a R r` is the points at most `r` from the circle of radius `R` about the axis `a` through `c`. -/
def ring : Prop := ∀ (c a : P3) (R r : Surd), c.Fit → a.Fit → R.Fit → r.Fit → 0 < R.val →
  (Solid.ring c a R r).no = none →
  (Solid.ring c a R r).body = {x | ∃ u : R3, dot u (pt a) = 0 ∧ dot u u = 1 ∧ dist2 x (pt c + R.val • u) ≤ r.val ^ 2}

/-! ### Outlines -/

/-- The turn of the plane by the angle `θ`. -/
noncomputable def rot (θ : ℝ) (v : ℝ × ℝ) : ℝ × ℝ := (Real.cos θ * v.1 - Real.sin θ * v.2, Real.sin θ * v.1 + Real.cos θ * v.2)

/-- The points of a leg from `a`: a segment; an arc about a centre, counter-clockwise or not, turning less than a whole
turn or a whole turn back to `a`; or a rational quadratic arc through a pole with the weight whose square is `w2`. -/
noncomputable def legPoints (a : ℝ × ℝ) : Solid.Leg → Set (ℝ × ℝ)
  | .to b => segment ℝ a (pt2 b)
  | .arc c ccw b => let c := pt2 c; let s : ℝ := if ccw then 1 else -1
    {x | ∃ Θ ∈ Ioc (0 : ℝ) (2 * Real.pi), c + rot (s * Θ) (a - c) = pt2 b ∧
      ∃ θ ∈ Icc (0 : ℝ) Θ, x = c + rot (s * θ) (a - c)}
  | .bend pole w2 b => let w := Real.sqrt w2.val
    {x | ∃ t ∈ Icc (0 : ℝ) 1, x = (((1 - t) ^ 2 + 2 * t * (1 - t) * w + t ^ 2)⁻¹) •
      ((1 - t) ^ 2 • a + (2 * t * (1 - t) * w) • pt2 pole + t ^ 2 • pt2 b)}

/-- The pieces of a closed outline: each leg from where the one before stops, the first from `start`. -/
noncomputable def pieces (start : Solid.P2) (legs : List Solid.Leg) : List (Set (ℝ × ℝ)) :=
  ((start :: legs.map Solid.Leg.stop).zip legs).map fun (a, l) => legPoints (pt2 a) l

/-- An outline is simple when no piece is a point and two pieces meet at most where they end. -/
def Simple (start : Solid.P2) (legs : List Solid.Leg) : Prop :=
  let ends := ((start :: legs.map Solid.Leg.stop).zip (legs.map Solid.Leg.stop)).map fun (a, b) => ({pt2 a, pt2 b} : Set (ℝ × ℝ))
  legs.getLast?.map Solid.Leg.stop = some start ∧
  ∀ i j : ℕ, i < j → ∀ P ∈ (pieces start legs)[i]?, ∀ Q ∈ (pieces start legs)[j]?, ∀ e ∈ ends[i]?, ∀ f ∈ ends[j]?,
    P ∩ Q ⊆ e ∩ f

/-- The region an outline encloses: with its edge, the points off the outline that it cuts off from far away. -/
def region (start : Solid.P2) (legs : List Solid.Leg) : Set (ℝ × ℝ) :=
  let curve := ⋃ P ∈ pieces start legs, P
  closure {x | x ∉ curve ∧ Bornology.IsBounded (connectedComponentIn curveᶜ x)}

/-! ### Profiles -/

/-- `extrudePath start legs lo hi` is the points over the region of a simple outline, between the two heights. -/
def extrudePath : Prop := ∀ (start : Solid.P2) (legs : List Solid.Leg) (lo hi : Surd), lo.Fit → hi.Fit →
  Simple start legs → lo.val < hi.val → (Solid.extrudePath start legs lo hi).no = none →
  (Solid.extrudePath start legs lo hi).body = {x | (x 0, x 1) ∈ region start legs ∧ lo.val ≤ x 2 ∧ x 2 ≤ hi.val}

/-- `revolvePath start legs` is the points whose distance from the z axis, with their height, is in the region of a
simple outline where `ρ ≥ 0`. -/
def revolvePath : Prop := ∀ (start : Solid.P2) (legs : List Solid.Leg) (s : Solid),
  Simple start legs → Solid.revolvePath start legs = .ok s →
  s.body = {x | (Real.sqrt (x 0 ^ 2 + x 1 ^ 2), x 2) ∈ region start legs}

/-! ### Placement -/

/-- `s.placed o i j k`, with `i`, `j` and `k` of one length and square to each other, is the image of `s` by
`x ↦ o + x₀ i + x₁ j + x₂ k`. -/
def placed : Prop := ∀ (s s' : Solid) (o i j k : P3), s.Fit → o.Fit → i.Fit → j.Fit → k.Fit →
  s.placed o i j k = .ok s' → s'.body = (fun x => pt o + x 0 • pt i + x 1 • pt j + x 2 • pt k) '' s.body

/-! ### Offsets -/

/-- The points of a solid's boundary that are not on a surface of its recipe that `opening` accepts, and the edges
where those meet the rest. -/
def kept (s : Solid) (opening : Surf → Bool) : Set R3 :=
  closure (frontier s.body \ {x | ∃ f ∈ Solid.surfsOf s, opening f = true ∧ f.sideAt (V3.at_ x) = 0})

/-- `s.grown t` is the points within `t` of `s`. -/
def grown : Prop := ∀ (s s' : Solid) (t : Surd), s.Fit → t.Fit → 0 < t.val →
  s.grown t = .ok s' → s'.body = near t.val s.body

/-- `s.hollowed t opening` is the points of `s` within `t` of its faces but the open ones. -/
def hollowed : Prop := ∀ (s s' : Solid) (t : Surd) (opening : Surf → Bool), s.Fit → t.Fit → 0 < t.val →
  s.hollowed t opening = .ok s' → s'.body = s.body ∩ near t.val (kept s opening)

/-- `s.wrapped t opening` is the points outside `s` within `t` of its faces but the open ones, with its faces. -/
def wrapped : Prop := ∀ (s s' : Solid) (t : Surd) (opening : Surf → Bool), s.Fit → t.Fit → 0 < t.val →
  s.wrapped t opening = .ok s' → s'.body = closure (near t.val (kept s opening) \ s.body)

/-! ### Features along a straight edge between two flat faces -/

/-- The solid between the two planes `n₁ · x = d₁` and `n₂ · x = d₂` near the segment from `p` to `q`, where they
cross: their intersection where the edge is convex, their union where it is concave. -/
def wedge (n₁ n₂ : R3) (d₁ d₂ : ℝ) (convex : Bool) : Set R3 :=
  if convex then {x | dot n₁ x ≤ d₁ ∧ dot n₂ x ≤ d₂} else {x | dot n₁ x ≤ d₁ ∨ dot n₂ x ≤ d₂}

/-- The points between the planes square to the segment from `p` to `q` through its two ends. -/
def slab (p q : R3) : Set R3 := {x | 0 ≤ dot (x - p) (q - p) ∧ dot (x - p) (q - p) ≤ dot (q - p) (q - p)}

/-- The segment from `p` to `q` is an edge of `s` between the two planes: near every point of it between its ends, `s`
is the wedge. -/
def Edge (s : Solid) (p q n₁ n₂ : R3) (d₁ d₂ : ℝ) (convex : Bool) : Prop :=
  p ≠ q ∧ cross n₁ n₂ ≠ 0 ∧ dot n₁ p = d₁ ∧ dot n₂ p = d₂ ∧ dot n₁ q = d₁ ∧ dot n₂ q = d₂ ∧
  ∀ m ∈ openSegment ℝ p q, ∃ ε > 0, ∀ x, dist2 x m < ε ^ 2 → (x ∈ s.body ↔ x ∈ wedge n₁ n₂ d₁ d₂ convex)

/-- `s.filleted pick r`, where `pick` takes the middle of one straight edge between two flat faces and nothing else,
is, between the planes square to the edge at its ends, `s` less what no ball of radius `r` in the wedge reaches, and
with what every ball of radius `r` outside it leaves: the round a rolling ball makes. -/
def filleted : Prop := ∀ (s s' : Solid) (pick : P3 → Bool) (r : Surd) (m : P3) (p q n₁ n₂ : R3) (d₁ d₂ : ℝ)
  (convex : Bool), s.Fit → r.Fit → Edge s p q n₁ n₂ d₁ d₂ convex → pt m = midpoint ℝ p q →
  (∀ x, pick x = true ↔ x = m) → s.filleted pick r = .ok s' →
  let W := wedge n₁ n₂ d₁ d₂ convex
  let E := euclid ⁻¹' Fillet.rounded r.val (euclid '' W)
  let F := euclid ⁻¹' Fillet.filled r.val (euclid '' W)
  s'.body ∩ slab p q = ((s.body \ (W \ E)) ∪ (F \ W)) ∩ slab p q

/-- The unit vector in the first face, square to the edge and away from it, into the wedge. -/
noncomputable def into (n₁ n₂ : R3) : R3 :=
  let u := cross n₁ (cross n₁ n₂)
  let u := if dot n₂ u ≤ 0 then u else -u
  (Real.sqrt (dot u u))⁻¹ • u

/-- `s.bevelled pick first (.two d e)`, where `pick` takes the middle of one convex straight edge between two flat
faces and `first` the first face, is, between the planes square to the edge at its ends, `s` less the points of the
wedge strictly on the edge's side of the plane along the edge through the line `d` into the first face and the line
`e` into the second. -/
def bevelled : Prop := ∀ (s s' : Solid) (pick : P3 → Bool) (first : Surf → Bool) (d e : Surd) (m : P3)
  (p q n₁ n₂ : R3) (d₁ d₂ : ℝ), s.Fit → d.Fit → e.Fit → 0 < d.val → 0 < e.val → Edge s p q n₁ n₂ d₁ d₂ true →
  pt m = midpoint ℝ p q → (∀ x, pick x = true ↔ x = m) →
  (∀ f ∈ Solid.surfsOf s, f.sideAt (V3.at_ p) = 0 → (first f = true ↔ ∀ x, f.sideAt (V3.at_ x) = 0 → dot n₁ x = d₁)) →
  s.bevelled pick first (.two d e) = .ok s' →
  let a := p + d.val • into n₁ n₂
  let b := p + e.val • into n₂ n₁
  let N := cross (b - a) (cross n₁ n₂)
  s'.body ∩ slab p q = (s.body \ {x ∈ wedge n₁ n₂ d₁ d₂ true | 0 < dot N (x - a) * dot N (p - a)}) ∩ slab p q

/-- What a mitred chamfer of the convex edge between `n₁ · x ≤ d₁` and `n₂ · x ≤ d₂` keeps: the side of the plane
through the lines at distance `e` into both faces, which in the faces' unit normals `uₖ = nₖ / |nₖ|` and offsets
`hₖ = dₖ / |nₖ|` is `(u₁ + u₂) · x ≤ h₁ + h₂ - e √(1 - (u₁ · u₂)²)`. -/
noncomputable def mitre (n₁ n₂ : R3) (d₁ d₂ e : ℝ) : Set R3 :=
  let a₁ := Real.sqrt (dot n₁ n₁)
  let a₂ := Real.sqrt (dot n₂ n₂)
  {x | dot (a₁⁻¹ • n₁ + a₂⁻¹ • n₂) x ≤ d₁ / a₁ + d₂ / a₂ - e * Real.sqrt (1 - (dot n₁ n₂ / (a₁ * a₂)) ^ 2)}

/-- `chamferAll s d false` is `s` cut back by `d` along both faces of every convex straight edge between two flat
faces, the cuts meeting as they fall at the corners. The kernel takes only convex solids, where these are all the
edges. -/
def chamferAll : Prop := ∀ (s t : Solid) (d : Surd), s.Fit → d.Fit → 0 < d.val →
  Solid.chamferAll s d false = .ok t →
  t.body = s.body ∩ {x | ∀ p q n₁ n₂ d₁ d₂, Edge s p q n₁ n₂ d₁ d₂ true → x ∈ mitre n₁ n₂ d₁ d₂ d.val}

/-! ### Faces drafted -/

/-- `s.drafted pick pull level cos sin`, for `s` the points within some planes `nᵢ · x ≤ dᵢ` square to `pull`, a unit
vector, is the same with each plane `pick` takes turned by the angle about its line on `pull · x = level`, so that it
leans inward as it rises along `pull`. -/
def drafted : Prop := ∀ (s s' : Solid) (pick : Surf → Bool) (pull : P3) (level cos sin : Surd)
  (planes : List (P3 × Surd)), s.Fit → pull.Fit → level.Fit → cos.Fit → sin.Fit →
  dot (pt pull) (pt pull) = 1 → cos.val ^ 2 + sin.val ^ 2 = 1 → 0 < cos.val →
  (∀ n ∈ planes, dot (pt n.1) (pt pull) = 0) →
  s.body = {x | ∀ n ∈ planes, dot (pt n.1) x ≤ n.2.val} →
  s.drafted pick pull level cos sin = .ok s' →
  s'.body = {x | ∀ n ∈ planes,
    let u := (Real.sqrt (dot (pt n.1) (pt n.1)))⁻¹ • pt n.1
    let d := n.2.val / Real.sqrt (dot (pt n.1) (pt n.1))
    if pick (.plane n.1 n.2) then dot (cos.val • u + sin.val • pt pull) x ≤ cos.val * d + sin.val * level.val
    else dot u x ≤ d}

/-! ### Angles -/

/-- `rooted a`, where it gives a pair `(c, s)`, gives the cosine and the sine of the angle of `a` degrees: `c` and `s`
take no square root of a negative number, and they denote the cosine and the sine of `a π / 180`. -/
def rooted : Prop := ∀ (a : ℚ) (c s : Surd), LeanKernel.rooted a = some (c, s) →
  c.Real ∧ s.Real ∧ c.val = Real.cos (a * Real.pi / 180) ∧ s.val = Real.sin (a * Real.pi / 180)

/-! ### Queries -/

/-- The volume reported is the volume of the solid's point set. -/
def volume : Prop := ∀ (s : Solid) (r : Report), s.Fit → s.report = .ok r → r.volume.val = (MeasureTheory.volume s.body).toReal

/-- The area reported is the area of the boundary of the solid's point set, without what has no volume beside it. -/
def area : Prop := ∀ (s : Solid) (r : Report) (a : Val), s.Fit → s.report = .ok r → r.area = some a →
  a.val = (MeasureTheory.Measure.hausdorffMeasure 2 (euclid '' frontier (closure (interior s.body)))).toReal

end LeanKernel.Spec
