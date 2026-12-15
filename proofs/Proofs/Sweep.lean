/-
What a moving body draws, and where its boundary is.

A body is where a function is not above zero; `F t p` is that function at time `t` for a place `p` that stands still. What
the body passes through from time 0 to 1 is `swept F`. Its boundary is on the body's first place, on its last, or where the
body moves along itself: where the rate of `F` is zero. This is the rule `Sweep.lean` and `Carry.lean` find walls by. At an
edge, where two functions are zero, their rates are not both above zero nor both below: one that is zero itself counts.
-/
import Mathlib

namespace Sweep

variable {X : Type*} [TopologicalSpace X]

/-- All that the body passes through. -/
def swept (F : ℝ → X → ℝ) : Set X := {p | ∃ t ∈ Set.Icc (0 : ℝ) 1, F t p ≤ 0}

/-- It is closed: what comes as near as one likes to it is in it. -/
theorem isClosed_swept {F : ℝ → X → ℝ} (h : Continuous fun x : ℝ × X => F x.1 x.2) : IsClosed (swept F) := by
  have c : IsClosed {x : Set.Icc (0 : ℝ) 1 × X | F x.1 x.2 ≤ 0} :=
    isClosed_le (h.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)) continuous_const
  have e : swept F = Prod.snd '' {x : Set.Icc (0 : ℝ) 1 × X | F x.1 x.2 ≤ 0} := by
    ext p; constructor
    · rintro ⟨t, ht, hp⟩; exact ⟨(⟨t, ht⟩, p), hp, rfl⟩
    · rintro ⟨⟨⟨t, ht⟩, q⟩, hp, rfl⟩; exact ⟨t, ht, hp⟩
  rw [e]; exact isClosedMap_snd_of_compactSpace _ c

/-- Nothing on the boundary is ever within the body. -/
theorem nonneg_of_frontier {F : ℝ → X → ℝ} (h : ∀ t, Continuous (F t)) {p : X} (hp : p ∈ frontier (swept F))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ F t p := by
  by_contra hn
  have o : IsOpen {q | F t q < 0} := isOpen_lt (h t) continuous_const
  exact hp.2 (mem_interior.2 ⟨_, fun q hq => ⟨t, ht, le_of_lt hq⟩, o, not_le.1 hn⟩)

/-- The boundary is on the first place of the body, on its last, or where it goes along itself. -/
theorem wall_or_end {F : ℝ → X → ℝ} (h : Continuous fun x : ℝ × X => F x.1 x.2) {p : X}
    (hp : p ∈ frontier (swept F)) :
    F 0 p = 0 ∨ F 1 p = 0 ∨ ∃ t ∈ Set.Ioo (0 : ℝ) 1, F t p = 0 ∧ deriv (fun s => F s p) t = 0 := by
  have one : ∀ t, Continuous (F t) := fun t => h.comp (continuous_const.prodMk continuous_id)
  have pos := fun {t : ℝ} => nonneg_of_frontier one hp (t := t)
  obtain ⟨t, ht, le⟩ := (isClosed_swept h).frontier_subset hp
  have zero : F t p = 0 := le_antisymm le (pos ht)
  rcases eq_or_lt_of_le ht.1 with rfl | a
  · exact Or.inl zero
  rcases eq_or_lt_of_le ht.2 with rfl | b
  · exact Or.inr (Or.inl zero)
  refine Or.inr (Or.inr ⟨t, ⟨a, b⟩, zero, IsLocalMin.deriv_eq_zero ?_⟩)
  filter_upwards [Ioo_mem_nhds a b] with s hs
  rw [zero]; exact pos ⟨hs.1.le, hs.2.le⟩

/-- One that is zero and rises has been below zero just before. -/
theorem neg_before {f : ℝ → ℝ} {t a : ℝ} (h : HasDerivAt f a t) (zero : f t = 0) (ha : 0 < a) :
    ∀ᶠ s in nhdsWithin t (Set.Iio t), f s < 0 := by
  have := (hasDerivAt_iff_tendsto_slope.1 h).mono_left (nhdsWithin_mono t (show Set.Iio t ⊆ {t}ᶜ from fun s hs => ne_of_lt hs))
  filter_upwards [this.eventually (lt_mem_nhds ha), self_mem_nhdsWithin] with s hs lt
  have : 0 < (f s - f t) / (s - t) := by simpa [slope_def_field] using hs
  have neg : s - t < 0 := sub_neg.2 lt
  rw [zero, sub_zero] at this
  by_contra hn
  exact absurd this (not_lt.2 (div_nonpos_of_nonneg_of_nonpos (not_lt.1 hn) neg.le))

/-- At an edge, where the body is where two functions are both not above zero: if neither way in time goes within it, zero is
from the one's rate to the other's, themselves counted. A test that asks for one above and one below zero misses the rest. -/
theorem edge {f g : ℝ → ℝ} {t a b : ℝ} (hf : HasDerivAt f a t) (hg : HasDerivAt g b t) (f0 : f t = 0) (g0 : g t = 0)
    (out : ∀ᶠ s in nhds t, 0 ≤ max (f s) (g s)) : a * b ≤ 0 := by
  have before : ∀ {f g : ℝ → ℝ} {a b t : ℝ}, HasDerivAt f a t → HasDerivAt g b t → f t = 0 → g t = 0 →
      (∀ᶠ s in nhds t, 0 ≤ max (f s) (g s)) → ¬(0 < a ∧ 0 < b) := by
    rintro f g a b t hf hg f0 g0 out ⟨ha, hb⟩
    obtain ⟨s, x, y, z⟩ := ((neg_before hf f0 ha).and ((neg_before hg g0 hb).and (out.filter_mono nhdsWithin_le_nhds))).exists
    exact absurd z (not_le.2 (max_lt x y))
  by_contra hn
  rcases mul_pos_iff.1 (not_le.1 hn) with h | h
  · exact before hf hg f0 g0 out h
  · -- With time run backwards.
    have f' : HasDerivAt (fun s => f (-s)) (-a) (-t) := by
      have := HasDerivAt.comp (-t) (h₂ := f) (h₂' := a) (by rwa [neg_neg]) (hasDerivAt_neg (-t))
      rw [mul_neg, mul_one] at this; exact this
    have g' : HasDerivAt (fun s => g (-s)) (-b) (-t) := by
      have := HasDerivAt.comp (-t) (h₂ := g) (h₂' := b) (by rwa [neg_neg]) (hasDerivAt_neg (-t))
      rw [mul_neg, mul_one] at this; exact this
    refine before f' g' (by simpa) (by simpa) ?_ ⟨neg_pos.2 h.1, neg_pos.2 h.2⟩
    have : Filter.Tendsto (fun s : ℝ => -s) (nhds (-t)) (nhds t) := by simpa using (continuous_neg (G := ℝ)).tendsto (-t)
    exact this.eventually out

/-- The rate, for a body whose own function is `f` and to which the place `p` is at `q t`: `f`'s slope along the way the place
goes as the body sees it. For a rigid motion that way is the turn's and the slide's together, backwards. -/
theorem rate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {q : ℝ → E} {t : ℝ}
    {n v : E} (hf : HasGradientAt f n (q t)) (hq : HasDerivAt q v t) : HasDerivAt (fun s => f (q s)) (inner ℝ n v) t := by
  have := hf.hasFDerivAt.comp_hasDerivAt t hq
  rw [InnerProductSpace.toDual_apply_apply] at this; exact this

/-! ### How a rigid body goes, in its own directions

`Motion.twist` and `Motion.sweep` in `Carry.lean`: at a time the body is turned by `R` and slid by `c`, and a place `q` of it
goes `R' q + c'`. Across its face there, whose normal the body has as `n`, that is `⟪R' q + c', R n⟫`, which is
`⟪Rᵀ R' q + Rᵀ c', n⟫`; and `Rᵀ R'` is skew, so that is `⟪w + ω × q, n⟫` by six numbers of the time alone. -/

/-- How fast a place of a body turned by `R` goes across its face there is how fast it goes in the body's own directions,
`R⁻¹ v`, across the face as the body has it. -/
theorem inner_turned {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (R : E ≃ₗᵢ[ℝ] E) (v n : E) :
    inner ℝ v (R n) = inner ℝ (R.symm v) n := by
  rw [← R.inner_map_map, R.apply_symm_apply]

/-- The turn's rate in the body's own directions is skew: `R` keeps lengths at all times, `Rᵀ R = 1`, whose rate is nothing. -/
theorem skew_of_orthogonal {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {R' : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (h : ∀ s, (R s)ᵀ * R s = 1) (hR : ∀ i j, HasDerivAt (fun s => R s i j) (R' i j) t) :
    ((R t)ᵀ * R')ᵀ = -((R t)ᵀ * R') := by
  ext i j
  have d : HasDerivAt (fun s => ((R s)ᵀ * R s) i j) (∑ k, (R' k i * R t k j + R t k i * R' k j)) t := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact HasDerivAt.sum fun k _ => (hR k i).mul (hR k j)
  have c : HasDerivAt (fun s => ((R s)ᵀ * R s) i j) 0 t := by simp only [h]; exact hasDerivAt_const _ _
  have z := d.unique c
  have swap : ∑ k, R' k i * R t k j = ∑ k, R t k j * R' k i := Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [Finset.sum_add_distrib, swap] at z
  simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.neg_apply]
  linarith

/-- A skew `A` turns about `ω`, with `ω` from its entries as `Motion.twist` takes them from the ways of three places. -/
theorem skew_mulVec {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ = -A) (p : Fin 3 → ℝ) :
    A.mulVec p = crossProduct ![(A 2 1 - A 1 2) / 2, (A 0 2 - A 2 0) / 2, (A 1 0 - A 0 1) / 2] p := by
  have e : ∀ i j, A j i = -A i j := fun i j => by simpa using congrFun (congrFun hA i) j
  have d : ∀ i, A i i = 0 := fun i => by linarith [e i i]
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, cross_apply, d, e 0 1, e 0 2, e 1 2] <;> ring

/-- And then how fast a place `q` of a face goes across it, `⟪w + ω × q, n⟫`, is `⟪w, n⟫ + ⟪ω, q × n⟫`: by the face's place
alone, `n` and `q × n`, and the time's `w` and `ω` alone, so that along the time at one place it is six numbers more. -/
theorem across_twist (w ω q n : Fin 3 → ℝ) :
    (w + crossProduct ω q) ⬝ᵥ n = w ⬝ᵥ n + ω ⬝ᵥ crossProduct q n := by
  simp [add_dotProduct, cross_apply, dotProduct, Fin.sum_univ_three]; ring

end Sweep
