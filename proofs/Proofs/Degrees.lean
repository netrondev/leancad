import Proofs.Specs
import Proofs.Turns

/-!
# The exact cosine and sine of an angle in degrees

In this file we prove that `rooted a`, where it gives a pair, gives the cosine and the sine of the angle of `a`
degrees (`Spec.rooted`). The angle is halved some number of times from a whole number of degrees, a multiple of 3°.
`rooted` writes that as whole multiples of 30° and 45° less a multiple of 36°, and composes the rotations by those
angles (`Val.IsTurn`). Each halving takes the square roots of `(1 + cos 2θ) / 2` and `(1 - cos 2θ) / 2`, which are
`|cos θ|` and `|sin θ|`, with the signs of the quarter turn that `θ` is in.

## Main statements

* `LeanKernel.rooted_spec`: where `rooted a` gives a pair, it is the rotation by `a` degrees.
* `LeanKernel.Spec.rooted_holds`: `Spec.rooted`.

## Tags

angle, degrees, cosine, sine, half angle, square root
-/

namespace LeanKernel
open Surd Val Real

/-- `root n`, for a positive natural number `n`, is fit and denotes `√n`. -/
theorem root_fit_val {n : ℕ} (h : 0 < n) : (root n).Fit ∧ (root n).val = √(n : ℝ) := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (sqrtRat?_isSome (q := (n : ℚ)) (by exact_mod_cast h))
  have e : root n = flat y := by simp [root, Surd.sqrtRat, Flat.sqrtRat, hy]
  have s := sqrtRat_spec' (y := flat y) (q := (n : ℚ)) (by simp [Surd.sqrtRat?, hy])
  rw [e]
  exact ⟨s.1, by rw [s.2.1]; simp⟩

/-- A numeral of the kernel's exact numbers is fit and denotes itself. -/
theorem ofNat_fit_val (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : Surd).Fit ∧ (OfNat.ofNat n : Surd).val = n :=
  ⟨fit_ofRat _, by show (ofRat ((n : ℕ) : ℚ)).val = _; rw [val_ofRat]; simp⟩

/-- A rotation by `t` is one by any angle with the same cosine and sine. -/
theorem turn_congr {z : Surd × Surd} {t u : ℝ} (h : IsTurn cos sin z t) (hc : cos t = cos u) (hs : sin t = sin u) :
    IsTurn cos sin z u :=
  ⟨h.1, h.2.1, h.2.2.1.trans hc, h.2.2.2.trans hs⟩

/-- A rotation by `t` is one by `t` and any whole number of turns. -/
theorem turn_shift {z : Surd × Surd} {t u : ℝ} (m : ℤ) (h : IsTurn cos sin z t) (e : u = t + m * (2 * π)) :
    IsTurn cos sin z u :=
  turn_congr h (by rw [e, cos_add_int_mul_two_pi]) (by rw [e, sin_add_int_mul_two_pi])

/-- The product of two rotations, as `rooted` forms it, is the rotation by the sum of their angles. -/
theorem rooted_turned_spec {x y : Surd × Surd} {s t : ℝ} (hx : IsTurn cos sin x s) (hy : IsTurn cos sin y t) :
    IsTurn cos sin (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1) (s + t) :=
  times_spec law_round hx hy

/-- A rotation composed `n` times with itself, as `rooted` does it, is the rotation by `n` times its angle. -/
theorem rooted_repeat_spec {z : Surd × Surd} {t : ℝ} (hz : IsTurn cos sin z t) : ∀ n : ℕ,
    IsTurn cos sin (Nat.repeat (fun w => (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)) n (1, 0)) (n * t)
  | 0 => by simpa [Nat.repeat] using one_turn law_round
  | n + 1 => by
    rw [Nat.repeat]
    have := rooted_turned_spec hz (rooted_repeat_spec hz n)
    exact turn_congr this (by push_cast; ring_nf) (by push_cast; ring_nf)

/-- The sine of 36°. -/
theorem sin_thirty_six : sin (π / 5) = √(10 - 2 * √5) / 4 := by
  have hs : 0 < sin (π / 5) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have h5 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  have hsq : (4 * sin (π / 5)) ^ 2 = 10 - 2 * √5 := by
    have := sin_sq_add_cos_sq (π / 5)
    rw [cos_pi_div_five] at this
    nlinarith
  rw [← hsq, sqrt_sq (by positivity)]
  ring

/-- The half that `rooted` multiplies by is fit and denotes `1 / 2`. -/
theorem half_fit_val : (ofRat (1 / 2)).Fit ∧ (ofRat (1 / 2)).val = 1 / 2 :=
  ⟨fit_ofRat _, by rw [val_ofRat]; norm_num⟩

/-- The rotation by 30° that `rooted` starts from. -/
theorem turn_thirty : IsTurn cos sin (root 3 * ofRat (1 / 2), ofRat (1 / 2)) (π / 6) := by
  obtain ⟨f3, v3⟩ := root_fit_val (n := 3) (by norm_num)
  obtain ⟨fh, vh⟩ := half_fit_val
  refine ⟨(mul_fit f3 fh).1, fh, ?_, ?_⟩
  · rw [val_mul f3.real fh.real, v3, vh, cos_pi_div_six]; push_cast; ring
  · rw [vh, sin_pi_div_six]

/-- The rotation by 45° that `rooted` starts from. -/
theorem turn_forty_five : IsTurn cos sin (root 2 * ofRat (1 / 2), root 2 * ofRat (1 / 2)) (π / 4) := by
  obtain ⟨f2, v2⟩ := root_fit_val (n := 2) (by norm_num)
  obtain ⟨fh, vh⟩ := half_fit_val
  refine ⟨(mul_fit f2 fh).1, (mul_fit f2 fh).1, ?_, ?_⟩
  · rw [val_mul f2.real fh.real, v2, vh, cos_pi_div_four]; push_cast; ring
  · rw [val_mul f2.real fh.real, v2, vh, sin_pi_div_four]; push_cast; ring

/-- The rotation by -36° that `rooted` starts from, given the root of `10 - 2√5` that it takes. -/
theorem turn_neg_thirty_six {y : Surd} (hy : (10 - 2 * root 5).root? = some y) :
    IsTurn cos sin ((1 + root 5) * ofRat (1 / 2) * ofRat (1 / 2), -y * ofRat (1 / 2) * ofRat (1 / 2)) (-(π / 5)) := by
  obtain ⟨f5, v5⟩ := root_fit_val (n := 5) (by norm_num)
  obtain ⟨fh, vh⟩ := half_fit_val
  obtain ⟨f10, v10⟩ := ofNat_fit_val 10
  obtain ⟨f2, v2⟩ := ofNat_fit_val 2
  have fm := (mul_fit f2 f5).1
  have fs := (sub_fit f10 fm).1
  obtain ⟨fy, vy, -⟩ := root_spec fs hy
  have f1' : (1 : Surd).Fit := fit_ofRat _
  have f1 := (add_fit f1' f5).1
  have fa := (mul_fit f1 fh).1
  have fn := (neg_fit fy).1
  have fb := (mul_fit fn fh).1
  refine ⟨(mul_fit fa fh).1, (mul_fit fb fh).1, ?_, ?_⟩
  · rw [val_mul fa.real fh.real, val_mul f1.real fh.real, val_add, Surd.val_one, v5, vh, cos_neg, cos_pi_div_five]
    push_cast; ring
  · rw [val_mul fb.real fh.real, val_mul fn.real fh.real, val_neg, vy, val_sub, val_mul f2.real f5.real, v10, v2, v5,
      vh, sin_neg, sin_thirty_six]
    push_cast; ring

/-- At the bottom of its halvings, `rooted` gives the rotation by the numerator of the angle it is given, in degrees.
The angle is a whole number of degrees there. -/
theorem rooted_go_zero_spec {T : Surd × Surd → Surd × Surd → Surd × Surd} {M : ℕ → Surd × Surd → Surd × Surd}
    (hT : ∀ {x y : Surd × Surd} {s t : ℝ}, IsTurn cos sin x s → IsTurn cos sin y t → IsTurn cos sin (T x y) (s + t))
    (hM : ∀ (n : ℕ) {z : Surd × Surd} {t : ℝ}, IsTurn cos sin z t → IsTurn cos sin (M n z) (n * t))
    {a : ℚ} {p : Surd × Surd} (h : rooted.go T M (ofRat (1 / 2)) 0 a = some p) :
    IsTurn cos sin p (a.num * π / 180) := by
  rw [rooted.go.eq_1] at h
  simp only [bind, Option.bind_eq_some_iff, pure] at h
  obtain ⟨k, hk, y, hy, h⟩ := h
  have h15 : ((a.num % 360).toNat + 36 * k) % 15 = 0 := by simpa using List.find?_some hk
  have enum : (a.num : ℝ) = 360 * ((a.num / 360 : ℤ) : ℝ) + ((a.num % 360).toNat : ℕ) := by
    have t : (((a.num % 360).toNat : ℕ) : ℤ) = a.num % 360 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
    exact_mod_cast (by omega : a.num = 360 * (a.num / 360) + (((a.num % 360).toNat : ℕ) : ℤ))
  set n := (a.num % 360).toNat
  have f := hM k (turn_neg_thirty_six hy)
  by_cases hb : (n + 36 * k) % 30 = 0
  · simp only [hb, ite_true, Option.some.injEq] at h
    subst h
    have e30 : (((n + 36 * k) / 30 : ℕ) : ℝ) * 30 = n + 36 * k := by
      exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hb)
    refine turn_shift (a.num / 360) (hT (hT (hM _ turn_thirty) (hM _ turn_forty_five)) f) ?_
    push_cast
    linear_combination (π / 180) * enum - (π / 180) * e30
  · simp only [hb, ite_false, Option.some.injEq] at h
    subst h
    rw [show n + 36 * k + 360 - 45 = n + 36 * k + 315 by omega]
    have e30 : (((n + 36 * k + 315) / 30 : ℕ) : ℝ) * 30 = n + 36 * k + 315 := by
      exact_mod_cast (by omega : (n + 36 * k + 315) / 30 * 30 = n + 36 * k + 315)
    refine turn_shift (a.num / 360 - 1) (hT (hT (hM _ turn_thirty) (hM _ turn_forty_five)) f) ?_
    push_cast
    linear_combination (π / 180) * enum - (π / 180) * e30

/-- After `n` halvings, `rooted` gives the rotation by the angle it is given, in degrees, where `2 ^ n` times that angle
is a whole number. -/
theorem rooted_go_spec {T : Surd × Surd → Surd × Surd → Surd × Surd} {M : ℕ → Surd × Surd → Surd × Surd}
    (hT : ∀ {x y : Surd × Surd} {s t : ℝ}, IsTurn cos sin x s → IsTurn cos sin y t → IsTurn cos sin (T x y) (s + t))
    (hM : ∀ (n : ℕ) {z : Surd × Surd} {t : ℝ}, IsTurn cos sin z t → IsTurn cos sin (M n z) (n * t)) :
    ∀ (n : ℕ) {a : ℚ} {p : Surd × Surd}, (a * 2 ^ n).den = 1 → rooted.go T M (ofRat (1 / 2)) n a = some p →
      IsTurn cos sin p (a * π / 180)
  | 0, a, p, hd, h => by
    have t := rooted_go_zero_spec hT hM h
    have e : ((a.num : ℚ) : ℝ) = (a : ℝ) := by
      rw [Rat.intCast_num_of_den_eq_one (by simpa using hd)]
    push_cast at e
    rwa [e] at t
  | n + 1, a, p, hd, h => by
    rw [rooted.go.eq_2] at h
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨⟨c, s'⟩, hg, x, hx, y, hy, rfl⟩ := h
    have ih := rooted_go_spec hT hM n (a := 2 * a) (by rwa [show 2 * a * 2 ^ n = a * 2 ^ (n + 1) by ring]) hg
    obtain ⟨fc, -, vc, -⟩ := ih
    set θ : ℝ := (a : ℝ) * π / 180 with hθ
    have v2 : ((2 * a : ℚ) : ℝ) * π / 180 = 2 * θ := by rw [hθ]; push_cast; ring
    rw [v2] at vc
    obtain ⟨fh, vh⟩ := half_fit_val
    have f1 : (1 : Surd).Fit := fit_ofRat _
    have fp := (add_fit f1 fc).1
    have fm := (sub_fit f1 fc).1
    obtain ⟨fx, vx, -⟩ := root_spec (mul_fit fp fh).1 hx
    obtain ⟨fy, vy, -⟩ := root_spec (mul_fit fm fh).1 hy
    rw [val_mul fp.real fh.real, val_add, Surd.val_one, vc, vh] at vx
    rw [val_mul fm.real fh.real, val_sub, Surd.val_one, vc, vh] at vy
    have cx : x.val = |cos θ| := by rw [vx, ← sqrt_sq_eq_abs, cos_sq θ]; ring_nf
    have sy : y.val = |sin θ| := by rw [vy, ← sqrt_sq_eq_abs, sin_sq_eq_half_sub θ]; ring_nf
    set r : ℚ := a - 360 * ((a / 360).floor : ℤ) with hr
    have fl : ((a / 360).floor : ℤ) = ⌊a / 360⌋ := rfl
    have r0 : (0 : ℝ) ≤ r := by
      have := Int.floor_le (a / 360)
      have : (0 : ℚ) ≤ r := by rw [hr, fl]; linarith
      exact_mod_cast this
    have r1 : (r : ℝ) < 360 := by
      have := Int.lt_floor_add_one (a / 360)
      have : r < (360 : ℚ) := by rw [hr, fl]; linarith
      exact_mod_cast this
    have er : θ = (r : ℝ) * π / 180 + (((a / 360).floor : ℤ) : ℝ) * (2 * π) := by rw [hθ, hr]; push_cast; ring
    have cr : cos θ = cos ((r : ℝ) * π / 180) := by rw [er, cos_add_int_mul_two_pi]
    have sr : sin θ = sin ((r : ℝ) * π / 180) := by rw [er, sin_add_int_mul_two_pi]
    have pi0 := pi_pos
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only
    · split_ifs
      exacts [(neg_fit fx).1, fx]
    · split_ifs
      exacts [(neg_fit fy).1, fy]
    · split_ifs with q
      · have q' : (90 : ℝ) < r ∧ (r : ℝ) < 270 := by exact_mod_cast q
        rw [val_neg, cx, abs_of_nonpos, neg_neg]
        rw [cr]
        apply cos_nonpos_of_pi_div_two_le_of_le <;> nlinarith
      · have q' : (r : ℝ) ≤ 90 ∨ (270 : ℝ) ≤ r := by
          rcases not_and_or.1 q with q | q
          · left; exact_mod_cast not_lt.1 q
          · right; exact_mod_cast not_lt.1 q
        rw [cx, abs_of_nonneg]
        rw [cr]
        rcases q' with q' | q'
        · apply cos_nonneg_of_neg_pi_div_two_le_of_le <;> nlinarith
        · rw [← cos_sub_two_pi]
          apply cos_nonneg_of_neg_pi_div_two_le_of_le <;> nlinarith
    · split_ifs with q
      · have q' : (180 : ℝ) < r := by exact_mod_cast q
        rw [val_neg, sy, abs_of_nonpos, neg_neg]
        rw [sr, ← sin_sub_two_pi]
        have := sin_nonneg_of_nonneg_of_le_pi (x := -((r : ℝ) * π / 180 - 2 * π)) (by nlinarith) (by nlinarith)
        rw [sin_neg] at this
        linarith
      · have q' : (r : ℝ) ≤ 180 := by exact_mod_cast not_lt.1 q
        rw [sy, abs_of_nonneg]
        rw [sr]
        apply sin_nonneg_of_nonneg_of_le_pi <;> nlinarith

/-- Where `rooted a` gives a pair, it is the rotation by `a` degrees: two fit numbers that denote its cosine and
sine. -/
theorem rooted_spec {a : ℚ} {p : Surd × Surd} (h : rooted a = some p) : IsTurn cos sin p (a * π / 180) := by
  dsimp only [rooted] at h
  split_ifs at h with hd
  refine rooted_go_spec rooted_turned_spec (fun n _ _ hz => rooted_repeat_spec hz n) _ ?_ h
  have e : (a.den : ℚ) = 2 ^ a.den.log2 := by exact_mod_cast hd
  rw [← e, Rat.mul_den_eq_num]
  simp

/-- `rooted` gives the cosine and the sine of the angle in degrees that it is given (`Spec.rooted`). -/
theorem Spec.rooted_holds : Spec.rooted := fun _ _ _ h =>
  let t := rooted_spec h
  ⟨t.1.real, t.2.1.real, t.2.2.1, t.2.2.2⟩

end LeanKernel
