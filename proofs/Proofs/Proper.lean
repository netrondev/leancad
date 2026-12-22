import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Proofs.Bounds
import Proofs.Meets

/-!
# Proper surfaces

In this file we state that every surface of a solid the kernel accepts is proper (`Surf.proper`): its numbers are those
of a surface of its kind, and its polynomial is not constant. So its polynomial has a point where its gradient is not
zero, and it is zero on no open set. This does not make its zero set a surface: that of a proper turned conic can still
be empty, a line, or a surface its polynomial only touches. A recipe with a surface that is not proper, such as a plane
with no normal or a cylinder of no radius, is refused (`Solid.no`).

The kernel checks a surface's numbers, and that its polynomial varies along one of a few lines (`Surf.varies`). Along a
line its polynomial is a polynomial in one variable, computed exactly, and one of positive degree takes two values.

## Main definitions

* `LeanKernel.Surf.fn`: the polynomial of a surface, as a function on space.

## Main statements

* `LeanKernel.Spec.accepted`: every surface of a recipe the kernel accepts is proper.
* `LeanKernel.Spec.varies`: the polynomial of a proper surface takes two values.
* `LeanKernel.Spec.thin`: the polynomial of a proper surface is zero on no open set.
* `LeanKernel.Spec.gradient`: the polynomial of a proper surface has a point where its gradient is not zero.
* `LeanKernel.Spec.accepted_surfaces`: so each surface of a recipe the kernel accepts is zero on no open set, and has a
  point where its gradient is not zero.

## Tags

implicit surface, degenerate surface, polynomial, gradient, analytic function
-/

open Set

namespace LeanKernel

/-- The polynomial of the surface `s`, as a function on space. -/
noncomputable def Surf.fn (s : Surf) (x : EuclideanSpace ℝ (Fin 3)) : ℝ := s.poly (V3.at_ x.ofLp)

namespace Spec

/-- Every surface of a recipe that the kernel accepts is proper. -/
def accepted : Prop := ∀ s : Solid, s.no = none → ∀ f ∈ s.surfsOf, f.proper = true

/-- The polynomial of a proper surface whose numbers are fit takes two different values. -/
def varies : Prop := ∀ f : Surf, f.Fit → f.proper = true → ∃ x y, f.fn x ≠ f.fn y

/-- The polynomial of a proper surface whose numbers are fit is zero on no open set. -/
def thin : Prop := ∀ f : Surf, f.Fit → f.proper = true → interior {x | f.fn x = 0} = ∅

/-- The polynomial of a proper surface whose numbers are fit has a point where its gradient is not zero. -/
def gradient : Prop := ∀ f : Surf, f.Fit → f.proper = true → ∃ x, fderiv ℝ f.fn x ≠ 0

end Spec

/-! ### Lines along which a surface's polynomial varies -/

/-- The point of space with the coordinates of `v`. -/
noncomputable def ofV3 (v : V3 ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![v.x, v.y, v.z]

theorem at_ofV3 (v : V3 ℝ) : V3.at_ (ofV3 v).ofLp = v := rfl

/-- The point and vectors a surface is drawn from are fit when its numbers are. -/
theorem Surf.frame_fit {f : Surf} (hf : f.Fit) : f.frame.1.Fit ∧ ∀ v ∈ f.frame.2, v.Fit := by
  have o : (0 : Surd).Fit := Surd.fit_ofRat 0
  cases f <;> simp_all [Surf.frame, Surf.Fit, vec, V3.Fit]

private theorem fit_sub3' {a b : P3} (ha : a.Fit) (hb : b.Fit) : (a - b).Fit :=
  ⟨(Surd.sub_fit ha.1 hb.1).1, (Surd.sub_fit ha.2.1 hb.2.1).1, (Surd.sub_fit ha.2.2 hb.2.2).1⟩

/-- A surface whose polynomial the kernel finds varying has a line, through a fit point and along a fit vector, along
which its polynomial has positive degree. -/
theorem Surf.varies_line {f : Surf} (hf : f.Fit) (h : f.varies = true) :
    ∃ o d : P3, o.Fit ∧ d.Fit ∧ 1 < (f.onLine o d).c.length := by
  obtain ⟨fo, fl⟩ := f.frame_fit hf
  have o : (0 : Surd).Fit := Surd.fit_ofRat 0
  have i : (1 : Surd).Fit := Surd.fit_ofRat 1
  have axes : ∀ e ∈ [vec 1 0 0, vec 0 1 0, vec 0 0 1], e.Fit := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro e (rfl | rfl | rfl) <;> exact ⟨by assumption, by assumption, by assumption⟩
  revert h fo fl
  unfold Surf.varies
  generalize f.frame = fr
  obtain ⟨o', l⟩ := fr
  intro h fo fl
  dsimp only at h fo fl
  obtain ⟨d, m, k⟩ := List.any_eq_true.1 h
  refine ⟨o', d, fo, ?_, by simpa using k⟩
  simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with (m | m) | ⟨v, mv, e, me, m⟩
  · exact fl d m
  · exact axes d (by simpa using m)
  · rcases m with rfl | rfl
    · exact fit_add3 (fl v mv) (axes e (by simpa using me))
    · exact fit_sub3' (fl v mv) (axes e (by simpa using me))

/-- A polynomial of positive degree takes two different values. -/
theorem Poly.two_values {P : Poly} (hP : P.Fit) (h : 1 < P.c.length) : ∃ s t, P.real.eval s ≠ P.real.eval t := by
  have ne : P.c ≠ [] := by rintro e; simp [e] at h
  have deg := (Poly.row_degree ne hP.2).1
  by_contra c
  simp only [not_exists, ne_eq, not_not] at c
  have e : P.real = Polynomial.C (P.real.eval 0) := Polynomial.funext fun t => by rw [c t 0, Polynomial.eval_C]
  have : P.real.natDegree = 0 := by rw [e, Polynomial.natDegree_C]
  simp only [Poly.real] at this
  omega

/-! ### A surface's polynomial is analytic -/

/-- Functions on space, added and multiplied pointwise. -/
noncomputable instance : Arith (EuclideanSpace ℝ (Fin 3) → ℝ) := ⟨fun x _ => x.val⟩

/-- `Analytic x g y` holds when `g` is analytic on all of space and is `y` at `x`. -/
def Analytic (x : EuclideanSpace ℝ (Fin 3)) (g : EuclideanSpace ℝ (Fin 3) → ℝ) (y : ℝ) : Prop :=
  AnalyticOnNhd ℝ g univ ∧ g x = y

theorem analytic_alike (x : EuclideanSpace ℝ (Fin 3)) : Alike (Analytic x) where
  add h k := ⟨h.1.add k.1, by rw [← h.2, ← k.2]; rfl⟩
  sub h k := ⟨h.1.sub k.1, by rw [← h.2, ← k.2]; rfl⟩
  mul h k := ⟨h.1.mul k.1, by rw [← h.2, ← k.2]; rfl⟩
  of _ := ⟨analyticOnNhd_const, rfl⟩

/-- The coordinates of space, as functions on it. -/
noncomputable def spaceCoords : V3 (EuclideanSpace ℝ (Fin 3) → ℝ) :=
  ⟨fun x => x.ofLp 0, fun x => x.ofLp 1, fun x => x.ofLp 2⟩

theorem spaceCoords_rel (x : EuclideanSpace ℝ (Fin 3)) : spaceCoords.Rel (Analytic x) (V3.at_ x.ofLp) := by
  have a : ∀ i : Fin 3, AnalyticOnNhd ℝ (fun x : EuclideanSpace ℝ (Fin 3) => x.ofLp i) univ :=
    fun i y _ => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).analyticAt y
  exact ⟨⟨a 0, rfl⟩, ⟨a 1, rfl⟩, ⟨a 2, rfl⟩⟩

/-- The polynomial of a surface whose numbers are fit is analytic on all of space. -/
theorem Surf.fn_analytic {f : Surf} (hf : f.Fit) : AnalyticOnNhd ℝ f.fn univ := by
  have e : f.fn = f.poly spaceCoords := funext fun x => ((analytic_alike x).poly hf (spaceCoords_rel x)).2.symm
  rw [e]
  exact ((analytic_alike 0).poly hf (spaceCoords_rel 0)).1

/-- The surfaces of a recipe whose numbers are fit are fit. -/
theorem Solid.fit_of_mem {s : Solid} (hs : s.Fit) {f : Surf} (hf : f ∈ s.surfsOf) : f.Fit := by
  induction s with
  | prim sides b =>
    simp only [Solid.surfsOf, List.mem_map] at hf
    obtain ⟨g, m, rfl⟩ := hf
    exact hs g m
  | union a b iha ihb | inter a b iha ihb | diff a b iha ihb =>
    simp only [Solid.surfsOf, List.mem_append] at hf
    exact hf.elim (iha hs.1) (ihb hs.2)
  | refused why => simp [Solid.surfsOf] at hf

namespace Spec

/-! ### The statements hold -/

theorem accepted_holds : accepted := by
  intro s h f hf
  induction s with
  | prim sides b =>
    simp only [Solid.no, Option.map_eq_none_iff, List.find?_eq_none, Bool.not_eq_true'] at h
    simp only [Solid.surfsOf, List.mem_map] at hf
    obtain ⟨⟨g, fl⟩, m, rfl⟩ := hf
    simpa using h _ m
  | union a b iha ihb | inter a b iha ihb | diff a b iha ihb =>
    simp only [Solid.no, Option.orElse_eq_none] at h
    simp only [Solid.surfsOf, List.mem_append] at hf
    exact hf.elim (iha h.1) (ihb h.2)
  | refused why => simp [Solid.surfsOf] at hf

theorem varies_holds : varies := by
  intro f hf hp
  have hv : f.varies = true := by
    simp only [Surf.proper, Bool.and_eq_true] at hp
    exact hp.2
  obtain ⟨o, d, ho, hd, k⟩ := f.varies_line hf hv
  obtain ⟨s, t, n⟩ := Poly.two_values (onLine_spec hf ho hd 0).1 k
  refine ⟨ofV3 (o.real + d.real.smul s), ofV3 (o.real + d.real.smul t), ?_⟩
  simp only [Surf.fn, at_ofV3]
  rwa [← (onLine_spec hf ho hd s).2, ← (onLine_spec hf ho hd t).2]

theorem thin_holds : thin := by
  intro f hf hp
  obtain ⟨x, y, n⟩ := varies_holds f hf hp
  refine Set.eq_empty_iff_forall_notMem.2 fun z m => n ?_
  have ev : f.fn =ᶠ[nhds z] 0 := Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 m) fun w k => k
  have z0 := (f.fn_analytic hf).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ z) ev
  rw [z0 (mem_univ x), z0 (mem_univ y)]
  rfl

theorem gradient_holds : gradient := by
  intro f hf hp
  obtain ⟨x, y, n⟩ := varies_holds f hf hp
  by_contra c
  simp only [not_exists, ne_eq, not_not] at c
  exact n (is_const_of_fderiv_eq_zero (differentiableOn_univ.1 (f.fn_analytic hf).differentiableOn) c x y)

/-- Each surface of a recipe that the kernel accepts, with fit numbers, is zero on no open set and has a point where
its gradient is not zero. -/
theorem accepted_surfaces {s : Solid} (hs : s.Fit) (h : s.no = none) {f : Surf} (hf : f ∈ s.surfsOf) :
    interior {x | f.fn x = 0} = ∅ ∧ ∃ x, fderiv ℝ f.fn x ≠ 0 :=
  have p := accepted_holds s h f hf
  ⟨thin_holds f (s.fit_of_mem hs hf) p, gradient_holds f (s.fit_of_mem hs hf) p⟩

/-- The statements can be met: a ball of radius 1 is accepted, and so its sphere is proper. -/
example : (Solid.ball (vec 0 0 0) 1).no = none := by decide +kernel

end Spec

end LeanKernel
