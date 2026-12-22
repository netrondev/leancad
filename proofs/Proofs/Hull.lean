import LeanKernel.Ops
import Proofs.Placed
import Proofs.Bounds
import Mathlib.Analysis.Convex.Hull

/-!
# Convex hulls of points

In this file we prove that the solid `Solid.hull` builds from a list of points that span a solid contains their convex
hull. Each of its planes passes through three of the points and has every point on one side, and the solid keeps that
side. So each point lies in the solid, and the solid, as an intersection of half-spaces, is convex. It follows that
`Solid.slidHull` contains everything a convex solid with those vertices passes through as it translates.

The kernel refuses points that span no solid, that is points of which no four are out of one plane (`Solid.solidly`),
and a refused part has no points. So each statement takes the condition the kernel tests: `Solid.solidly points` for
`hull`, and the same of the points and the points moved by `d` for `slidHull`. The corners of a tetrahedron, and those
of a square with the square moved off its plane, meet it (`solidly_tetrahedron`, `solidly_slidSquare`).

We do not prove the converse here, that no point outside the convex hull of the points lies in the solid.

## Main definitions

* `LeanKernel.toR3`: a point of `V3 ℝ` as a point of `R3`.
* `LeanKernel.Below pts n d`: every point of `pts` lies on the side `n · x ≤ d` of the plane.

## Main statements

* `LeanKernel.hull_eq`: `Solid.hull` of points that span a solid is an intersection of half-spaces, each containing all
  the points.
* `LeanKernel.hull_holds`: the convex hull of points that span a solid lies in `Solid.hull`.
* `LeanKernel.slidHull_holds`: each vertex, translated by any fraction of `d`, lies in `Solid.slidHull`, where the
  points and the points moved by `d` span a solid.
* `LeanKernel.solidly_tetrahedron`, `LeanKernel.solidly_slidSquare`: the conditions can be met.

## Tags

convex hull, half-space, supporting plane, translation, swept volume
-/

namespace LeanKernel
open Surd

/-- `toR3 v` is the point of `R3` with the coordinates of `v`. -/
def toR3 (v : V3 ℝ) : R3 := ![v.x, v.y, v.z]

/-- `V3.at_` undoes `toR3`. -/
theorem at_toR3 (v : V3 ℝ) : V3.at_ (toR3 v) = v := by cases v; rfl

section
variable {a b : P3}
theorem fit_sub3 (h : a.Fit) (k : b.Fit) : (a - b).Fit :=
  ⟨(sub_fit h.1 k.1).1, (sub_fit h.2.1 k.2.1).1, (sub_fit h.2.2 k.2.2).1⟩
theorem real_sub3 (a b : P3) : (a - b).real = a.real - b.real := by apply V3.ext' <;> exact val_sub _ _
theorem fit_neg3 (h : a.Fit) : (-a).Fit := ⟨(neg_fit h.1).1, (neg_fit h.2.1).1, (neg_fit h.2.2).1⟩
theorem real_neg3 (a : P3) : (-a).real = ⟨-a.real.x, -a.real.y, -a.real.z⟩ := by
  apply V3.ext' <;> exact val_neg _
end

/-- `Below pts n d` holds when `n` and `d` are well-formed and every point of `pts` satisfies `n · x ≤ d`. -/
def Below (pts : List P3) (n : P3) (d : Surd) : Prop :=
  n.Fit ∧ d.Fit ∧ ∀ x ∈ pts, n.real.dot x.real - d.val ≤ 0

/-- A real number whose sign is at most zero is nonpositive. -/
theorem sign_nonpos {v : ℝ} (h : ((SignType.sign v : SignType) : ℤ) ≤ 0) : v ≤ 0 := by
  rcases lt_trichotomy v 0 with l | e | g
  · exact l.le
  · exact e.le
  · rw [sign_pos g] at h; simp at h

/-- A real number whose sign is at least zero is nonnegative. -/
theorem sign_nonneg' {v : ℝ} (h : 0 ≤ ((SignType.sign v : SignType) : ℤ)) : 0 ≤ v := by
  rcases lt_trichotomy v 0 with l | e | g
  · rw [sign_neg l] at h; simp at h
  · exact e.ge
  · exact g.le

/-- Both entries of a pair from `Brep.pairs l` are elements of `l`. -/
theorem mem_pairs {α : Type} {p q : α} : ∀ {l : List α}, (p, q) ∈ Brep.pairs l → p ∈ l ∧ q ∈ l
  | [], h => by simp [Brep.pairs] at h
  | x :: rest, h => by
    simp only [Brep.pairs, List.mem_append, List.mem_map, Prod.mk.injEq] at h
    rcases h with ⟨y, m, rfl, rfl⟩ | h
    · exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ m⟩
    · have := mem_pairs h; exact ⟨List.mem_cons_of_mem _ this.1, List.mem_cons_of_mem _ this.2⟩

/-- Every element kept by a fold that keeps some elements of a list comes from the accumulator or from the list. -/
theorem mem_keep {α : Type} (keep : List α → α → Bool) :
    ∀ (l acc : List α) {x : α}, x ∈ l.foldl (fun acc s => if keep acc s then acc else s :: acc) acc → x ∈ acc ∨ x ∈ l
  | [], _, _, h => .inl h
  | s :: l, acc, x, h => by
    rcases mem_keep keep l _ h with m | m
    · dsimp only at m
      split_ifs at m
      · exact .inl m
      · rcases List.mem_cons.1 m with rfl | m
        · exact .inr (List.mem_cons_self ..)
        · exact .inl m
    · exact .inr (List.mem_cons_of_mem _ m)

/-- The fold that drops repeated points keeps every point of the accumulator and of the list. -/
theorem keep_all : ∀ (l acc : List P3) {x : P3}, x ∈ acc ∨ x ∈ l →
    x ∈ l.foldl (fun acc p => if acc.any (fun q => decide (q = p)) then acc else p :: acc) acc
  | [], _, _, h => by simpa using h
  | s :: l, acc, x, h => by
    apply keep_all l
    simp only [List.mem_cons] at h
    dsimp only
    split_ifs with e
    · rcases h with m | rfl | m
      · exact .inl m
      · obtain ⟨q, mq, eq⟩ := List.any_eq_true.1 e
        exact .inl (by simpa using (of_decide_eq_true eq) ▸ mq)
      · exact .inr m
    · rcases h with m | rfl | m
      · exact .inl (List.mem_cons_of_mem _ m)
      · exact .inl (List.mem_cons_self ..)
      · exact .inr m

/-- A plane through three of the points, oriented so that all the points lie on its inner side, satisfies `Below`. -/
theorem plane_of {pts : List P3} (fit : ∀ x ∈ pts, x.Fit) {p q r : P3} (hp : p ∈ pts) (hq : q ∈ pts) (hr : r ∈ pts)
    {s : Surf} (h : (let n := (q - p).cross (r - p)
      if n.isZero then none else
        let d := n.dot p
        let s := pts.map fun x => (n.dot x - d).sign
        if s.all (· ≤ 0) then some (Surf.plane n d) else if s.all (· ≥ 0) then some (.plane (-n) (-d)) else none) = some s) :
    ∃ n d, s = .plane n d ∧ Below pts n d := by
  have nf : ((q - p).cross (r - p)).Fit := fit_cross (fit_sub3 (fit q hq) (fit p hp)) (fit_sub3 (fit r hr) (fit p hp))
  have df := fit_dot nf (fit p hp)
  have v : ∀ x ∈ pts, ((((q - p).cross (r - p)).dot x - ((q - p).cross (r - p)).dot p).sign : ℤ) =
      ((SignType.sign (((q - p).cross (r - p)).real.dot x.real - (((q - p).cross (r - p)).dot p).val) : SignType) : ℤ) := by
    intro x mx
    rw [sign_spec (sub_fit (fit_dot nf (fit x mx)) df).1, val_sub, real_dot nf (fit x mx)]
  simp only at h
  split_ifs at h with z below above
  · simp only [Option.some.injEq] at h; subst h
    refine ⟨_, _, rfl, nf, df, fun x mx => sign_nonpos ?_⟩
    rw [← v x mx]
    exact of_decide_eq_true (List.all_eq_true.1 below _ (List.mem_map_of_mem mx))
  · simp only [Option.some.injEq] at h; subst h
    refine ⟨_, _, rfl, fit_neg3 nf, (neg_fit df).1, fun x mx => ?_⟩
    have := sign_nonneg' (by rw [← v x mx]; exact of_decide_eq_true (List.all_eq_true.1 above _ (List.mem_map_of_mem mx)))
    rw [real_neg3, val_neg]; simp only [V3.dot] at this ⊢; linarith

/-- `Solid.hull` of points that span a solid is the intersection of the inner sides of planes, each of which has all
the points on its inner side. -/
theorem hull_eq {points : List P3} (fit : ∀ x ∈ points, x.Fit) (hs : Solid.solidly points = true) :
    ∃ (L : List Surf) (box : Option Box), Solid.hull points = .prim (L.map (·, false)) box ∧
      ∀ pl ∈ L, ∃ n d, pl = Surf.plane n d ∧ Below points n d := by
  refine ⟨_, _, (ite_eq_right (by simp [hs]) : Solid.hull points = _).trans rfl, ?_⟩
  intro pl mpl
  have sub : ∀ x ∈ points.foldl (fun acc p => if acc.any (fun q => decide (q = p)) then acc else p :: acc) [], x ∈ points :=
    fun x m => (mem_keep (fun acc p => acc.any fun q => decide (q = p)) points [] m).resolve_left (by simp)
  have fit' := fun x m => fit x (sub x m)
  rcases mem_keep _ _ _ mpl with h | h
  · simp at h
  obtain ⟨⟨p, q⟩, mpq, h⟩ := List.mem_flatMap.1 h
  obtain ⟨r, mr, e⟩ := List.mem_filterMap.1 h
  obtain ⟨n, d, rfl, nf, df, below⟩ := plane_of fit' (mem_pairs mpq).1 (mem_pairs mpq).2 mr e
  exact ⟨n, d, rfl, nf, df, fun x mx => below x (keep_all points [] (.inr mx))⟩

/-- The side of a point relative to a plane is the sign of `n · v - d`. -/
theorem plane_side {n : P3} {d : Surd} (v : V3 ℝ) : (Surf.plane n d).sideAt v = SignType.sign (n.real.dot v - d.val) := rfl

/-- Every point of the convex hull of points that span a solid lies in `Solid.hull`. -/
theorem hull_holds {points : List P3} (fit : ∀ x ∈ points, x.Fit) (hs : Solid.solidly points = true) :
    convexHull ℝ {y | ∃ x ∈ points, y = toR3 x.real} ⊆ (Solid.hull points).body := by
  obtain ⟨L, box, e, hL⟩ := hull_eq fit hs
  rw [e]
  apply convexHull_min
  · rintro y ⟨x, mx, rfl⟩
    simp only [Solid.body, Set.mem_setOf_eq, List.mem_map]
    rintro _ ⟨pl, mpl, rfl⟩
    obtain ⟨n, d, rfl, -, -, below⟩ := hL pl mpl
    simp only [Bool.false_eq_true, ite_false, at_toR3, plane_side]
    exact sign_nonpos_iff.2 (below x mx)
  · intro a ha b hb s t hs ht hst
    simp only [Solid.body, Set.mem_setOf_eq, List.mem_map] at ha hb ⊢
    rintro _ ⟨pl, mpl, rfl⟩
    obtain ⟨n, d, rfl, -, -, -⟩ := hL pl mpl
    have A := ha _ ⟨_, mpl, rfl⟩; have B := hb _ ⟨_, mpl, rfl⟩
    simp only [Bool.false_eq_true, ite_false, plane_side, sign_nonpos_iff] at A B ⊢
    simp only [V3.at_, V3.dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at A B ⊢
    have e : d.val = s * d.val + t * d.val := by rw [← add_mul, hst, one_mul]
    nlinarith [mul_nonneg hs (neg_nonneg.2 A), mul_nonneg ht (neg_nonneg.2 B)]

/-- Each vertex `x`, translated by `u d` for `0 ≤ u ≤ 1`, lies in `Solid.slidHull`, where the points and the points moved
by `d` span a solid. As that solid is convex, it contains everything a convex solid with these vertices passes through
as it translates by `d`. -/
theorem slidHull_holds {points : List P3} {d : P3} (fit : ∀ x ∈ points, x.Fit) (hd : d.Fit)
    (hs : Solid.solidly (points ++ points.map (· + d)) = true) {x : P3} (mx : x ∈ points)
    {u : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 1) : toR3 (x.real + d.real.smul u) ∈ (Solid.slidHull points d).body := by
  have f : ∀ y ∈ points ++ points.map (· + d), y.Fit := by
    intro y my
    rcases List.mem_append.1 my with m | m
    · exact fit y m
    · obtain ⟨z, mz, rfl⟩ := List.mem_map.1 m; exact fit_add3 (fit z mz) hd
  apply hull_holds f hs
  have a : toR3 x.real ∈ {y | ∃ x ∈ points ++ points.map (· + d), y = toR3 x.real} := ⟨x, List.mem_append_left _ mx, rfl⟩
  have b : toR3 (x + d).real ∈ {y | ∃ x ∈ points ++ points.map (· + d), y = toR3 x.real} :=
    ⟨x + d, List.mem_append_right _ (List.mem_map_of_mem mx), rfl⟩
  have := (convex_convexHull ℝ _) (subset_convexHull ℝ _ a) (subset_convexHull ℝ _ b) (sub_nonneg.2 u1) u0 (by ring)
  convert this using 1
  rw [real_add]
  funext i; fin_cases i <;> simp [toR3, V3.smul, add_x, add_y, add_z] <;> ring

/-- The corners of a tetrahedron span a solid, so `hull_holds` applies to them. -/
theorem solidly_tetrahedron : Solid.solidly [vec 0 0 0, vec 1 0 0, vec 0 1 0, vec 0 0 1] = true := by decide +kernel

/-- The corners of a unit square in `z = 0`, with the square moved by `(0, 0, 1)`, span a solid, so `slidHull_holds`
applies to them. -/
theorem solidly_slidSquare :
    let square := [vec 0 0 0, vec 1 0 0, vec 1 1 0, vec 0 1 0]
    Solid.solidly (square ++ square.map (· + vec 0 0 1)) = true := by decide +kernel

end LeanKernel
