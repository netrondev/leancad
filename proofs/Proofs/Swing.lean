import Proofs.Quadrature

/-!
# Elliptic integrals

This file proves that an elliptic integral lies in the kernel's enclosure of it. Over angles the integral is
$\int w(\cos θ) \sqrt{p \cos^2 θ + q \cos θ + r}\,dθ$. Substituting the tangent of the half angle turns it into an
integral of polynomials, whose enclosure is proved.

## Main definitions

* `LeanKernel.Swing.val`: the value of the integral that a `Swing` denotes.

## Main statements

* `LeanKernel.by_tangent`: the substitution of the tangent of the half angle.
* `LeanKernel.Swing.enclose_spec`: an integral lies in its enclosure.

## Tags

elliptic integral, half-angle substitution, Weierstrass substitution, interval enclosure
-/

open MeasureTheory Set intervalIntegral Real

namespace LeanKernel

/-- `x.Eq v` holds when `x` is a number the kernel has computed and that `v` is its real value. -/
def Surd.Eq (x : Surd) (v : ℝ) : Prop := x.Fit ∧ x.val = v

theorem eqOf (q : ℚ) : (Surd.ofRat q).Eq q := ⟨Surd.fit_ofRat q, Surd.val_ofRat q⟩
theorem eqNat (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : Surd).Eq (OfNat.ofNat n) := by
  have := eqOf (OfNat.ofNat n); push_cast at this; exact this
theorem Surd.Eq.add {x y : Surd} {v w : ℝ} (a : x.Eq v) (b : y.Eq w) : (x + y).Eq (v + w) :=
  ⟨(Surd.add_fit a.1 b.1).1, by rw [Surd.val_add, a.2, b.2]⟩
theorem Surd.Eq.sub {x y : Surd} {v w : ℝ} (a : x.Eq v) (b : y.Eq w) : (x - y).Eq (v - w) :=
  ⟨(Surd.sub_fit a.1 b.1).1, by rw [Surd.val_sub, a.2, b.2]⟩
theorem Surd.Eq.neg {x : Surd} {v : ℝ} (a : x.Eq v) : (-x).Eq (-v) := ⟨(Surd.neg_fit a.1).1, by rw [Surd.val_neg, a.2]⟩
theorem Surd.Eq.mul {x y : Surd} {v w : ℝ} (a : x.Eq v) (b : y.Eq w) : (x * y).Eq (v * w) :=
  ⟨(Surd.mul_fit a.1 b.1).1, by rw [Surd.val_mul a.1.real b.1.real, a.2, b.2]⟩
theorem Surd.Eq.div {x y : Surd} {v w : ℝ} (a : x.Eq v) (b : y.Eq w) : (x / y).Eq (v / w) :=
  ⟨(Surd.div_spec a.1 b.1).1, by rw [(Surd.div_spec a.1 b.1).2, a.2, b.2]⟩

theorem Surd.Eq.neg_iff {x : Surd} {v : ℝ} (a : x.Eq v) : x.sign < 0 ↔ v < 0 := by
  have z : ∀ s : SignType, (s : ℤ) < 0 ↔ s = -1 := by decide
  rw [Surd.sign_spec a.1, z, sign_eq_neg_one_iff, a.2]

/-- The factor that multiplies the square root. -/
noncomputable def Weight.val : Weight → ℝ → ℝ
  | .one, _ => 1
  | .cos, s => s
  | .square, s => s ^ 2
  | .«over» k, s => 1 / (s + k.val)

/-- The integrand, in terms of the angle's cosine. -/
noncomputable def swung (w : ℝ → ℝ) (p q r : ℝ) (θ : ℝ) : ℝ := w (cos θ) * √(p * cos θ ^ 2 + q * cos θ + r)

/-- The value of the integral that `x` denotes. -/
noncomputable def Swing.val (x : Swing) : ℝ := ∫ θ in arccos x.hi.val..arccos x.lo.val, swung x.weight.val x.p.val x.q.val x.r.val θ

theorem cos_two_arctan (t : ℝ) : cos (2 * arctan t) = (1 - t ^ 2) / (1 + t ^ 2) := by
  have p : 0 < 1 + t ^ 2 := by positivity
  rw [cos_two_mul, cos_arctan, div_pow, one_pow, sq_sqrt p.le]; field_simp; ring

/-- The substitution of the tangent of the half angle. -/
theorem by_tangent {w : ℝ → ℝ} {p q r s₀ s₁ : ℝ} (hw : ContinuousOn w (Icc (-1) 1)) (h0 : 0 ≤ s₀) (h : s₀ ≤ s₁) (h1 : s₁ ≤ 1) :
    ∫ θ in arccos s₁..arccos s₀, swung w p q r θ = ∫ t in √((1 - s₁) / (1 + s₁))..√((1 - s₀) / (1 + s₀)),
      w ((1 - t ^ 2) / (1 + t ^ 2)) * √(p * ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 + q * ((1 - t ^ 2) / (1 + t ^ 2)) + r) * (2 / (1 + t ^ 2)) := by
  rw [Iv.arccos_arctan h0 (h.trans h1), Iv.arccos_arctan (h0.trans h) h1]
  have c : Continuous (swung w p q r) :=
    (hw.comp_continuous continuous_cos fun θ => ⟨neg_one_le_cos θ, cos_le_one θ⟩).mul (by fun_prop)
  have e := integral_comp_mul_deriv (f := fun t => 2 * arctan t) (f' := fun t => 2 / (1 + t ^ 2)) (g := swung w p q r)
    (a := √((1 - s₁) / (1 + s₁))) (b := √((1 - s₀) / (1 + s₀)))
    (fun t _ => by have := (hasDerivAt_arctan t).const_mul 2; convert this using 1; ring)
    (Continuous.continuousOn (by
      have : ∀ t : ℝ, 1 + t ^ 2 ≠ 0 := fun t => by positivity
      fun_prop (disch := exact this _))) c
  rw [← e]
  refine integral_congr fun t _ => ?_
  simp only [Function.comp, swung, cos_two_arctan]

/-- Measuring the angle from the other side. -/
theorem from_back {w w' : ℝ → ℝ} {p q r s₀ s₁ : ℝ} (hw : ∀ s, w' s = w (-s)) :
    ∫ θ in arccos (-s₀)..arccos (-s₁), swung w' p (-q) r θ = ∫ θ in arccos s₁..arccos s₀, swung w p q r θ := by
  rw [arccos_neg, arccos_neg, ← integral_comp_sub_left _ π]
  refine integral_congr fun θ _ => ?_
  simp only [swung, hw, cos_pi_sub, neg_neg]; congr 2; ring

namespace Swing

/-- A `Swing` is fit when its numbers are fit, its cosines are in increasing order, and its `k` is greater than 1. -/
def Fit (x : Swing) : Prop := x.p.Fit ∧ x.q.Fit ∧ x.r.Fit ∧ x.lo.Fit ∧ x.hi.Fit ∧ -1 ≤ x.lo.val ∧ x.lo.val ≤ x.hi.val ∧ x.hi.val ≤ 1 ∧
  ∀ k, x.weight = .«over» k → k.Fit ∧ 1 < k.val

variable {x : Swing} {n : ℕ}

theorem Fit.eqs (h : x.Fit) : x.p.Eq x.p.val ∧ x.q.Eq x.q.val ∧ x.r.Eq x.r.val ∧ x.lo.Eq x.lo.val ∧ x.hi.Eq x.hi.val :=
  ⟨⟨h.1, rfl⟩, ⟨h.2.1, rfl⟩, ⟨h.2.2.1, rfl⟩, ⟨h.2.2.2.1, rfl⟩, ⟨h.2.2.2.2.1, rfl⟩⟩

theorem one_eq : (1 : Surd).Eq 1 := ⟨Surd.fit_ofRat 1, by rw [show (1 : Surd) = Surd.ofRat 1 from rfl, Surd.val_ofRat]; simp⟩
theorem zero_eq : (0 : Surd).Eq 0 := ⟨Surd.fit_ofRat 0, by rw [show (0 : Surd) = Surd.ofRat 0 from rfl, Surd.val_ofRat]; simp⟩
theorem two_eq : (2 : Surd).Eq 2 := ⟨Surd.fit_ofRat 2, by rw [show (2 : Surd) = Surd.ofRat 2 from rfl, Surd.val_ofRat]; simp⟩

/-- The factor that multiplies the square root, with the angle measured from one side or the other. -/
noncomputable def facing (w : Weight) (back : Bool) (s : ℝ) : ℝ := w.val (if back then -s else s)

/-- The two endpoints in terms of the half angle's tangent, and what is under the square root. -/
theorem ends (m : ℕ) {s : Surd} {v : ℝ} (h : s.Eq v) (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    (tangent s m).Holds √((1 - v) / (1 + v)) := by
  have e := (one_eq.sub h).div (one_eq.add h)
  have := Iv.ofSurd_spec m e.1.real
  rw [e.2] at this
  exact Iv.sqrtOfSquare_spec m this (div_nonneg (by linarith) (by linarith))

/-- `least k n s` is positive, and no more than `k - 1` and the square of the half-angle tangent of the cosine `s`
together. -/
theorem least_spec {k s : Surd} {v : ℝ} (fk : k.Eq k.val) (k1 : 1 < k.val) (h : s.Eq v) (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    0 < least k n s ∧ (least k n s : ℝ) ≤ k.val - 1 + √((1 - v) / (1 + v)) ^ 2 := by
  have k0 : 0 < k.val - 1 := by linarith
  have of : ∀ {y : Surd} {v : ℝ}, y.Eq v → (Iv.ofSurd y (3 * n)).Holds v := fun e => e.2 ▸ Iv.ofSurd_spec _ e.1.real
  have t0 : 0 ≤ (tangent s (3 * n)).lo := Iv.sqrtLo_nonneg _ _
  have t1 := (ends (3 * n) h h0 h1).1
  have t0' : (0 : ℝ) ≤ (tangent s (3 * n)).lo := by exact_mod_cast t0
  have sq : ((tangent s (3 * n)).lo : ℝ) * (tangent s (3 * n)).lo ≤ √((1 - v) / (1 + v)) ^ 2 := by
    rw [pow_two]; exact mul_self_le_mul_self t0' t1
  unfold least
  simp only
  split_ifs with l
  · have low := (of (fk.sub one_eq)).1
    exact ⟨add_pos_of_pos_of_nonneg l (mul_self_nonneg _), by push_cast; linarith⟩
  · have top := (of (one_eq.div (fk.sub one_eq))).2
    have hi0 : (0 : ℝ) < (Iv.ofSurd (1 / (k - 1)) (3 * n)).hi := (one_div_pos.2 k0).trans_le top
    have low := (one_div_le hi0 k0).2 top
    refine ⟨add_pos_of_pos_of_nonneg (one_div_pos.2 (by exact_mod_cast hi0)) (mul_self_nonneg _), ?_⟩
    push_cast; linarith

theorem part_spec (h : x.Fit) (back : Bool) {lo hi : Surd} {v₀ v₁ : ℝ} (hlo : lo.Eq v₀) (hhi : hi.Eq v₁)
    (h0 : 0 ≤ v₀) (le : v₀ ≤ v₁) (h1 : v₁ ≤ 1) : (x.part n back lo hi).Holds
      (∫ θ in arccos v₁..arccos v₀, swung (facing x.weight back) x.p.val (if back then -x.q.val else x.q.val) x.r.val θ) := by
  obtain ⟨hp, hq, hr, -, -⟩ := h.eqs
  have hk := h.2.2.2.2.2.2.2.2
  set q := if back then -x.q.val else x.q.val with eq
  have hq' : (if back then -x.q else x.q).Eq q := by cases back <;> simp [eq, hq, hq.neg]
  have cont : ContinuousOn (facing x.weight back) (Icc (-1) 1) := by
    unfold facing
    cases w : x.weight with
    | one => exact continuousOn_const
    | cos =>
      have : Continuous fun s : ℝ => if back then -s else s := by cases back <;> simp <;> fun_prop
      exact this.continuousOn
    | square =>
      have : Continuous fun s : ℝ => (if back then -s else s) ^ 2 := by cases back <;> simp <;> fun_prop
      exact this.continuousOn
    | «over» k =>
      have k1 := (hk k w).2
      refine continuousOn_const.div (by
        have : Continuous fun s : ℝ => (if back then -s else s) + k.val := by cases back <;> simp <;> fun_prop
        exact this.continuousOn) fun s hs z => ?_
      have := hs.1; have := hs.2
      have z : (if back then -s else s) + k.val = 0 := z
      cases back
      · rw [if_neg (by simp)] at z; linarith
      · rw [if_pos rfl] at z; linarith
  rw [by_tangent cont h0 le h1]
  have tl : √((1 - v₁) / (1 + v₁)) ≤ √((1 - v₀) / (1 + v₀)) :=
    Real.sqrt_le_sqrt (div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith))
  have t₀ := ends (3 * n) hlo h0 (le.trans h1); have t₁ := ends (3 * n) hhi (h0.trans le) h1
  have of : ∀ {y : Surd} {v : ℝ}, y.Eq v → (Iv.ofSurd y (3 * n)).Holds v := fun e => e.2 ▸ Iv.ofSurd_spec _ e.1.real
  set U : List ℝ := [x.p.val + q + x.r.val, 0, 2 * (x.r.val - x.p.val), 0, x.p.val - q + x.r.val] with hU
  have under : List.Forall₂ Iv.Holds ([x.p + (if back then -x.q else x.q) + x.r, 0, 2 * (x.r - x.p), 0,
      x.p - (if back then -x.q else x.q) + x.r].map fun x => Iv.ofSurd x (3 * n)) U :=
    .cons (of ((hp.add hq').add hr)) (.cons (of zero_eq) (.cons (of (two_eq.mul (hr.sub hp))) (.cons (of zero_eq)
      (.cons (of ((hp.sub hq').add hr)) .nil))))
  -- The radicand is that polynomial divided by the square of `1 + t²`.
  have root : ∀ t : ℝ, √(x.p.val * ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 + q * ((1 - t ^ 2) / (1 + t ^ 2)) + x.r.val) =
      √(polyVal U t) / (1 + t ^ 2) := fun t => by
    have p : 0 < 1 + t ^ 2 := by positivity
    rw [show x.p.val * ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 + q * ((1 - t ^ 2) / (1 + t ^ 2)) + x.r.val = polyVal U t / (1 + t ^ 2) ^ 2 by
      simp only [hU, polyVal, List.foldr]; field_simp; ring, Real.sqrt_div' _ (by positivity), Real.sqrt_sq p.le]
  have whole : ∀ l : List ℚ, List.Forall₂ Iv.Holds (l.map Iv.ofRat) (l.map (fun q : ℚ => (q : ℝ))) := fun l => by
    induction l with
    | nil => exact .nil
    | cons q l ih => exact .cons (Iv.holds_ofRat q) ih
  have go : ∀ {num den : List Iv} {N D : List ℝ} {low : ℚ}, List.Forall₂ Iv.Holds num N → List.Forall₂ Iv.Holds den D →
      0 < low → (∀ t, √((1 - v₁) / (1 + v₁)) ≤ t → (low : ℝ) ≤ polyVal D t) →
      (∀ t : ℝ, facing x.weight back ((1 - t ^ 2) / (1 + t ^ 2)) * (2 / (1 + t ^ 2) ^ 2) = polyVal N t / polyVal D t) →
      (Integral.enclose n num den ([x.p + (if back then -x.q else x.q) + x.r, 0, 2 * (x.r - x.p), 0,
        x.p - (if back then -x.q else x.q) + x.r].map fun x => Iv.ofSurd x (3 * n)) low
        (tangent hi (3 * n)) (tangent lo (3 * n))).Holds
      (∫ t in √((1 - v₁) / (1 + v₁))..√((1 - v₀) / (1 + v₀)), facing x.weight back ((1 - t ^ 2) / (1 + t ^ 2)) *
        √(x.p.val * ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 + q * ((1 - t ^ 2) / (1 + t ^ 2)) + x.r.val) * (2 / (1 + t ^ 2))) := by
    intro num den N D low hN hD pos above same
    have := Integral.enclose_spec n hN hD under t₁ t₀ tl pos fun t ht => above t ht.1
    convert this using 1
    refine integral_congr fun t _ => ?_
    simp only [Integral.under, root, ← same]
    have p : 1 + t ^ 2 ≠ 0 := by positivity
    field_simp
  have two : List.Forall₂ Iv.Holds ([2].map Iv.ofRat) [(2 : ℝ)] := by simpa using whole [2]
  unfold part
  simp only
  cases w : x.weight with
  | one =>
    simp only [w] at go
    refine go (D := [1, 0, 2, 0, 1]) two (by simpa using whole [1, 0, 2, 0, 1]) one_pos (fun t _ => ?_) fun t => ?_
    · simp only [polyVal, List.foldr, Rat.cast_one]; nlinarith [sq_nonneg t, sq_nonneg (t * t)]
    · simp only [polyVal, List.foldr, facing, Weight.val]; rw [one_mul]; congr 1 <;> ring
  | cos =>
    simp only [w] at go
    refine go (N := if back then [-2, 0, 2] else [2, 0, -2]) (D := [1, 0, 3, 0, 3, 0, 1])
      (by cases back <;> [simpa using whole [2, 0, -2]; simpa using whole [-2, 0, 2]]) (by simpa using whole [1, 0, 3, 0, 3, 0, 1]) one_pos (fun t _ => ?_) fun t => ?_
    · simp only [polyVal, List.foldr, Rat.cast_one]; nlinarith [sq_nonneg t, sq_nonneg (t * t), sq_nonneg (t * t * t)]
    · have p : 1 + t ^ 2 ≠ 0 := by positivity
      have e : polyVal [1, 0, 3, 0, 3, 0, 1] t = (1 + t ^ 2) ^ 3 := by
        simp only [polyVal, List.foldr]; ring
      rw [e]
      cases back <;> simp only [polyVal, List.foldr, facing, Weight.val, Bool.false_eq_true, ite_true, ite_false] <;>
        field_simp <;> ring
  | square =>
    simp only [w] at go
    refine go (N := [2, 0, -4, 0, 2]) (D := [1, 0, 4, 0, 6, 0, 4, 0, 1]) (by simpa using whole [2, 0, -4, 0, 2])
      (by simpa using whole [1, 0, 4, 0, 6, 0, 4, 0, 1]) one_pos (fun t _ => ?_) fun t => ?_
    · simp only [polyVal, List.foldr, Rat.cast_one]
      nlinarith [sq_nonneg t, sq_nonneg (t * t), sq_nonneg (t * t * t), sq_nonneg (t * t * t * t)]
    · have p : 1 + t ^ 2 ≠ 0 := by positivity
      have e : polyVal [1, 0, 4, 0, 6, 0, 4, 0, 1] t = (1 + t ^ 2) ^ 4 := by
        simp only [polyVal, List.foldr]; ring
      rw [e]
      cases back <;> simp only [polyVal, List.foldr, facing, Weight.val, Bool.false_eq_true, ite_true, ite_false] <;>
        field_simp <;> ring
  | «over» k =>
    have fk : k.Eq k.val := ⟨(hk k w).1, rfl⟩
    have k1 := (hk k w).2
    have low := least_spec (n := n) fk k1 hhi (h0.trans le) h1
    simp only [w] at go
    refine go (D := [if back then k.val - 1 else k.val + 1, 0, (if back then k.val - 1 else k.val + 1) + (if back then k.val + 1 else k.val - 1),
      0, if back then k.val + 1 else k.val - 1]) two ?_ (by split; exacts [low.1, one_pos]) (fun t ht => ?_) fun t => ?_
    · have a : (if back then k - 1 else k + 1).Eq (if back then k.val - 1 else k.val + 1) := by
        cases back <;> simp [fk.sub one_eq, fk.add one_eq]
      have c : (if back then k + 1 else k - 1).Eq (if back then k.val + 1 else k.val - 1) := by
        cases back <;> simp [fk.sub one_eq, fk.add one_eq]
      exact .cons (of a) (.cons (of zero_eq) (.cons (of (a.add c)) (.cons (of zero_eq) (.cons (of c) .nil))))
    · have t2 := sq_nonneg t; have t4 := sq_nonneg (t * t)
      have m0 := Real.sqrt_nonneg ((1 - v₁) / (1 + v₁))
      cases back <;> simp only [polyVal, List.foldr, Bool.false_eq_true, ite_true, ite_false]
      · push_cast
        nlinarith [mul_nonneg t2 (by linarith : (0 : ℝ) ≤ k.val), mul_nonneg t4 (by linarith : (0 : ℝ) ≤ k.val - 1)]
      · refine low.2.trans ?_
        have := pow_le_pow_left₀ m0 ht 2
        nlinarith [mul_nonneg t2 (by linarith : (0 : ℝ) ≤ k.val - 1), mul_nonneg t4 (by linarith : (0 : ℝ) ≤ k.val)]
    · have p : 0 < 1 + t ^ 2 := by positivity
      have t2 := sq_nonneg t
      cases back
      · have d : (1 - t ^ 2) / (1 + t ^ 2) + k.val = ((k.val + 1) + (k.val - 1) * t ^ 2) / (1 + t ^ 2) := by field_simp; ring
        have e : polyVal [k.val + 1, 0, k.val + 1 + (k.val - 1), 0, k.val - 1] t = (1 + t ^ 2) * ((k.val + 1) + (k.val - 1) * t ^ 2) := by
          simp only [polyVal, List.foldr]; ring
        have q : 0 < (k.val + 1) + (k.val - 1) * t ^ 2 := by nlinarith
        simp only [facing, Weight.val, Bool.false_eq_true, ite_false, d, e]; simp only [polyVal, List.foldr]; field_simp; ring
      · have d : -((1 - t ^ 2) / (1 + t ^ 2)) + k.val = ((k.val - 1) + (k.val + 1) * t ^ 2) / (1 + t ^ 2) := by field_simp; ring
        have e : polyVal [k.val - 1, 0, k.val - 1 + (k.val + 1), 0, k.val + 1] t = (1 + t ^ 2) * ((k.val - 1) + (k.val + 1) * t ^ 2) := by
          simp only [polyVal, List.foldr]; ring
        have q : 0 < (k.val - 1) + (k.val + 1) * t ^ 2 := by nlinarith
        simp only [facing, Weight.val, ite_true, d, e]; simp only [polyVal, List.foldr]; field_simp; ring

/-- An integral lies in its enclosure, at any number of bits. -/
theorem enclose_spec (h : x.Fit) : (x.enclose n).Holds x.val := by
  obtain ⟨-, -, -, hlo, hhi⟩ := h.eqs
  have l := h.2.2.2.2.2.1; have le := h.2.2.2.2.2.2.1; have g := h.2.2.2.2.2.2.2.1
  have fore : facing x.weight false = x.weight.val := rfl
  have aft : ∀ s₀ s₁, ∫ θ in arccos (-s₀)..arccos (-s₁), swung (facing x.weight true) x.p.val (-x.q.val) x.r.val θ =
      ∫ θ in arccos s₁..arccos s₀, swung x.weight.val x.p.val x.q.val x.r.val θ := fun s₀ s₁ => from_back fun s => rfl
  unfold enclose
  split_ifs with a b
  · have a := hhi.neg_iff.1 a
    have := part_spec (n := n) h true hhi.neg hlo.neg (by linarith) (by linarith) (by linarith)
    simp only [ite_true] at this
    rw [aft] at this; exact this
  · have a := not_lt.1 (mt hhi.neg_iff.2 a); have b := hlo.neg_iff.1 b
    have i := part_spec (n := n) h false zero_eq hhi le_rfl a g
    have j := part_spec (n := n) h true zero_eq hlo.neg le_rfl (by linarith) (by linarith)
    simp only [ite_true, Bool.false_eq_true, ite_false, fore] at i j
    have z := aft x.lo.val 0
    rw [neg_zero] at z
    rw [z] at j
    have c : ∀ u v, IntervalIntegrable (swung x.weight.val x.p.val x.q.val x.r.val) volume u v := fun u v => by
      refine Continuous.intervalIntegrable ?_ u v
      refine Continuous.mul ?_ (by fun_prop)
      cases w : x.weight with
      | one => exact continuous_const
      | cos => exact continuous_cos
      | square => exact continuous_cos.pow 2
      | «over» k => 
        have k1 := (h.2.2.2.2.2.2.2.2 k w).2
        have c : Continuous fun θ : ℝ => cos θ + k.val := by fun_prop
        have ne : ∀ θ : ℝ, cos θ + k.val ≠ 0 := fun θ => by have := neg_one_le_cos θ; linarith
        exact continuous_const.div c ne
    rw [val, ← integral_add_adjacent_intervals (c _ (arccos 0)) (c _ _)]
    exact Iv.holds_add i j
  · have b := not_lt.1 (mt hlo.neg_iff.2 b)
    have := part_spec (n := n) h false hlo hhi b le g
    simp only [Bool.false_eq_true, ite_false, fore] at this
    exact this

end Swing
end LeanKernel
