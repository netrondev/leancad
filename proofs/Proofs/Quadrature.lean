import Proofs.Series
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Quadrature by power series

In this file we prove that the kernel's enclosure of `∫ num / den · √under` contains it. Over an interval, the integral
is that of the power series about the midpoint, and the remainder is the next even-order coefficient taken somewhere
in the interval, by **Taylor's theorem** with the Lagrange remainder.

## Main definitions

* `LeanKernel.Integral.under`: the integrand.
* `LeanKernel.Integral.Fits`: what is known of the integrand between two points.

## Main statements

* `LeanKernel.integral_pows`: integrals of powers over both halves of an interval.
* `LeanKernel.span_integral`: an interval's integral from the power series about its midpoint.
* `LeanKernel.Integral.enclose_spec`: the enclosure contains the integral.

## Tags

quadrature, Taylor series, Lagrange remainder, interval enclosure
-/

open PowerSeries MeasureTheory Set intervalIntegral

namespace LeanKernel

theorem sqrt_analytic {f : ℝ → ℝ} {x : ℝ} (h : AnalyticAt ℝ f x) (p : 0 < f x) : AnalyticAt ℝ (fun t => √(f t)) x := by
  have e : (fun t => √(f t)) =ᶠ[nhds x] fun t => Real.exp (Real.log (f t) * (1 / 2)) := by
    filter_upwards [h.continuousAt.eventually (lt_mem_nhds p)] with t ht
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht]
  exact ((h.log p).mul analyticAt_const).rexp.congr e.symm

/-- Integrals of powers over both halves of an interval. The integral $\int_{-1}^{1} s^j\,ds$ is `2 / (j + 1)` for an
even `j`, and zero for an odd one. -/
theorem integral_pows (c : ℕ → ℝ) (k : ℕ) : ∫ s in (-1 : ℝ)..1, ∑ j ∈ Finset.range (2 * k), c j * s ^ j =
    ∑ j ∈ Finset.range k, c (2 * j) * (2 / (2 * j + 1)) := by
  rw [integral_finsetSum fun j _ => (by fun_prop : Continuous _).intervalIntegrable _ _]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have a : (-1 : ℝ) ^ (2 * k + 1) = -1 := Odd.neg_one_pow ⟨k, rfl⟩
    have e : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := Even.neg_one_pow ⟨k + 1, by ring⟩
    simp only [intervalIntegral.integral_const_mul, integral_pow, a, e, one_pow]
    push_cast; ring

/-- An interval's integral is that of the power series about its midpoint, plus a number between the bounds of the next
even-order coefficient. -/
theorem span_integral {f : ℝ → ℝ} {m h l u : ℝ} {k : ℕ} (k0 : 0 < k) (h0 : 0 < h)
    (hf : ∀ t ∈ Icc (m - h) (m + h), AnalyticAt ℝ f t)
    (bound : ∀ t ∈ Icc (m - h) (m + h), l ≤ coeff (2 * k) (stepped f t h) ∧ coeff (2 * k) (stepped f t h) ≤ u) :
    ∃ c, l ≤ c ∧ c ≤ u ∧ ∫ t in (m - h)..(m + h), f t =
      c * (2 * h / (2 * k + 1)) + ∑ j ∈ Finset.range k, coeff (2 * j) (stepped f m h) * (2 * h / (2 * j + 1)) := by
  have inside : ∀ s ∈ Icc (-1 : ℝ) 1, h * s + m ∈ Icc (m - h) (m + h) := fun s hs => by
    constructor <;> nlinarith [hs.1, hs.2]
  have cont : ContinuousOn (fun s => f (h * s + m)) (Icc (-1) 1) := fun s hs =>
    ((hf _ (inside s hs)).continuousAt.comp (f := fun s => h * s + m) (by fun_prop)).continuousWithinAt
  -- At each point, the remainder is a bounded multiple of the power.
  have rest : ∀ s ∈ Icc (-1 : ℝ) 1, l * s ^ (2 * k) ≤ f (h * s + m) - ∑ j ∈ Finset.range (2 * k), coeff j (stepped f m h) * s ^ j ∧
      f (h * s + m) - ∑ j ∈ Finset.range (2 * k), coeff j (stepped f m h) * s ^ j ≤ u * s ^ (2 * k) := by
    intro s hs
    have mid : m ∈ Icc (m - h) (m + h) := ⟨by linarith, by linarith⟩
    by_cases z : s = 0
    · subst z
      obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ']
      simp [-coeff_zero_eq_constantCoeff, coeff_stepped_zero]
    have ne : m ≠ h * s + m := by simpa using ⟨h0.ne', z⟩
    have sub : uIcc m (h * s + m) ⊆ Icc (m - h) (m + h) := uIcc_subset_Icc mid (inside s hs)
    have uq : UniqueDiffOn ℝ (uIcc m (h * s + m)) := uniqueDiffOn_uIcc ne
    obtain ⟨n, hn⟩ : ∃ n, 2 * k = n + 1 := ⟨2 * k - 1, by omega⟩
    obtain ⟨t, ht, e⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) ne
      (fun x hx => (hf x (sub hx)).contDiffAt.contDiffWithinAt)
    have sum : taylorWithinEval f n (uIcc m (h * s + m)) m (h * s + m) =
        ∑ j ∈ Finset.range (2 * k), coeff j (stepped f m h) * s ^ j := by
      rw [taylor_within_apply, hn]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [iteratedDerivWithin_eq_iteratedDeriv uq (hf m mid).contDiffAt left_mem_uIcc, stepped, coeff_rescale, taylor, coeff_mk,
        smul_eq_mul, add_sub_cancel_right, mul_pow]
      ring
    have last : f (h * s + m) - ∑ j ∈ Finset.range (2 * k), coeff j (stepped f m h) * s ^ j = coeff (2 * k) (stepped f t h) * s ^ (2 * k) := by
      rw [← sum, e, stepped, coeff_rescale, taylor, coeff_mk, add_sub_cancel_right, mul_pow, hn]; ring
    rw [last]
    have p : 0 ≤ s ^ (2 * k) := (even_two_mul k).pow_nonneg s
    have b := bound t (sub (uIoo_subset_uIcc_self ht))
    exact ⟨mul_le_mul_of_nonneg_right b.1 p, mul_le_mul_of_nonneg_right b.2 p⟩
  set P : ℝ → ℝ := fun s => ∑ j ∈ Finset.range (2 * k), coeff j (stepped f m h) * s ^ j with hP
  have Pc : Continuous P := by fun_prop
  have Ri : IntervalIntegrable (fun s => f (h * s + m) - P s) volume (-1) 1 :=
    (cont.sub Pc.continuousOn).intervalIntegrable_of_Icc (by norm_num)
  have top : ∫ s in (-1 : ℝ)..1, s ^ (2 * k) = 2 / (2 * k + 1) := by
    rw [integral_pow, Odd.neg_one_pow ⟨k, rfl⟩]; push_cast; ring
  have q : (0 : ℝ) < 2 / (2 * k + 1) := by positivity
  have low : l * (2 / (2 * k + 1)) ≤ ∫ s in (-1 : ℝ)..1, f (h * s + m) - P s := by
    rw [← top, ← intervalIntegral.integral_const_mul]
    exact integral_mono_on (by norm_num) ((by fun_prop : Continuous _).intervalIntegrable _ _) Ri fun s hs => (rest s hs).1
  have high : ∫ s in (-1 : ℝ)..1, f (h * s + m) - P s ≤ u * (2 / (2 * k + 1)) := by
    rw [← top, ← intervalIntegral.integral_const_mul]
    exact integral_mono_on (by norm_num) Ri ((by fun_prop : Continuous _).intervalIntegrable _ _) fun s hs => (rest s hs).2
  refine ⟨(∫ s in (-1 : ℝ)..1, f (h * s + m) - P s) / (2 / (2 * k + 1)), (le_div_iff₀ q).2 low, (div_le_iff₀ q).2 high, ?_⟩
  have e := integral_comp_mul_add (a := -1) (b := 1) f h0.ne' m
  rw [show h * -1 + m = m - h by ring, show h * 1 + m = m + h by ring, smul_eq_mul] at e
  have s := integral_sub (cont.intervalIntegrable_of_Icc (by norm_num)) (Pc.intervalIntegrable (μ := volume) (-1) 1)
  rw [e, hP, integral_pows] at s
  rw [s]
  have : ∀ S : ℝ, (h⁻¹ * (∫ t in (m - h)..(m + h), f t) - S) / (2 / (2 * k + 1)) * (2 * h / (2 * k + 1)) =
      (∫ t in (m - h)..(m + h), f t) - h * S := fun S => by field_simp
  rw [this, Finset.mul_sum]
  have : ∑ j ∈ Finset.range k, h * (coeff (2 * j) (stepped f m h) * (2 / (2 * (j : ℝ) + 1))) =
      ∑ j ∈ Finset.range k, coeff (2 * j) (stepped f m h) * (2 * h / (2 * j + 1)) :=
    Finset.sum_congr rfl fun j _ => by ring
  rw [this]; ring

namespace Integral

/-- The integrand. -/
noncomputable def under (n d u : List ℝ) (t : ℝ) : ℝ := polyVal n t / polyVal d t * √(polyVal u t)

/-- What is known of the integrand between two points, together with a bound that its denominator stays above there. -/
structure Fits (i : Known) (n d u : List ℝ) (a b : ℝ) : Prop where
  num : List.Forall₂ (Fix.Holds i.b) i.num n
  den : List.Forall₂ (Fix.Holds i.b) i.den d
  und : List.Forall₂ (Fix.Holds i.b) i.under u
  pos : 0 < i.low
  low : ∀ t ∈ Icc a b, (i.low : ℝ) ≤ polyVal d t * 2 ^ i.b

variable {i : Known} {n d u : List ℝ} {a b : ℝ}

theorem Fits.sub (h : Fits i n d u a b) {a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) : Fits i n d u a' b' :=
  ⟨h.num, h.den, h.und, h.pos, fun t ht => h.low t ⟨ha.trans ht.1, ht.2.trans hb⟩⟩

theorem Fits.above (h : Fits i n d u a b) {t : ℝ} (ht : t ∈ Icc a b) : 0 < polyVal d t :=
  pos_of_mul_pos_left ((by exact_mod_cast h.pos : (0 : ℝ) < i.low).trans_le (h.low t ht)) (Fix.two_pos _).le

theorem Fits.continuous (h : Fits i n d u a b) : ContinuousOn (under n d u) (Icc a b) := fun t ht => by
  have c := fun p => (polyVal_analytic p t).continuousAt
  exact (((c n).div (c d) (h.above ht).ne').mul (Real.continuous_sqrt.continuousAt.comp (c u))).continuousWithinAt

theorem Fits.integrable (h : Fits i n d u a b) (ab : a ≤ b) : IntervalIntegrable (under n d u) volume a b :=
  h.continuous.intervalIntegrable_of_Icc ab

theorem rough_spec (h : Fits i n d u a b) (ab : a ≤ b) {x long : Fix} (hx : ∀ t ∈ Icc a b, x.Holds i.b t)
    (hl : long.Holds i.b (b - a)) : (rough i x long).Holds i.b (∫ t in a..b, under n d u t) := by
  have p := Fix.two_pos i.b
  have at_ : ∀ {p : List Fix} {q : List ℝ}, List.Forall₂ (Fix.Holds i.b) p q → ∀ t ∈ Icc a b,
      ((Series.ofPoly 1 i.b p x ⟨0, 0⟩)[0]!).Holds i.b (polyVal q t) := fun hp t ht => by
    have := Series.ofPoly_spec 1 hp (hx t ht) Fix.holds_zero 0 (by rw [Series.ofPoly_size]; norm_num)
    rwa [coeff_stepped_zero] at this
  unfold rough
  simp only
  set e := max i.low ((Series.ofPoly 1 i.b i.den x ⟨0, 0⟩)[0]!).lo with he
  have e0 : 0 < e := h.pos.trans_le (le_max_left _ _)
  set v := ((Series.ofPoly 1 i.b i.num x ⟨0, 0⟩)[0]!.mul i.b ⟨0, (Fix.inv i.b ⟨e, e⟩).hi⟩).mul i.b
    (((Series.ofPoly 1 i.b i.under x ⟨0, 0⟩)[0]!).sqrt i.b) with hv
  have all : ∀ t ∈ Icc a b, v.Holds i.b (under n d u t) := fun t ht => by
    refine Fix.holds_mul (Fix.holds_mul (at_ h.num t ht) ?_) (Fix.holds_sqrt (at_ h.und t ht))
    have dp := h.above ht
    have le : (e : ℝ) ≤ polyVal d t * 2 ^ i.b := by
      rw [he]; push_cast; exact max_le (h.low t ht) (at_ h.den t ht).1
    have e0' : (0 : ℝ) < e := by exact_mod_cast e0
    have top := (Fix.holds_inv (b := i.b) (u := ⟨e, e⟩) (x := e / 2 ^ i.b) (by simp [Fix.Holds, p.ne']) e0).2
    refine ⟨by change ((0 : ℤ) : ℝ) ≤ _; rw [Int.cast_zero]; exact (mul_pos (inv_pos.2 dp) p).le, le_trans ?_ top⟩
    refine mul_le_mul_of_nonneg_right ((inv_le_inv₀ dp (by positivity)).2 ((div_le_iff₀ p).2 le)) p.le
  rcases ab.eq_or_lt with rfl | lt
  · rw [integral_same, ← mul_zero (under n d u a), show (0 : ℝ) = a - a by ring]
    exact Fix.holds_mul (all a ⟨le_rfl, le_rfl⟩) hl
  have l0 : 0 < b - a := sub_pos.2 lt
  rw [show ∫ t in a..b, under n d u t = (∫ t in a..b, under n d u t) / (b - a) * (b - a) by field_simp]
  refine Fix.holds_mul ?_ hl
  constructor
  · rw [← div_le_iff₀ p, le_div_iff₀ l0, mul_comm, ← smul_eq_mul, ← intervalIntegral.integral_const]
    exact integral_mono_on ab (by simp) (h.integrable ab) fun t ht => (div_le_iff₀ p).2 (all t ht).1
  · rw [← le_div_iff₀ p, div_le_iff₀ l0, mul_comm _ (b - a), ← smul_eq_mul, ← intervalIntegral.integral_const]
    exact integral_mono_on ab (h.integrable ab) (by simp) fun t ht => (le_div_iff₀ p).2 (all t ht).2

theorem series_spec (h : Fits i n d u a b) {k : ℕ} (k0 : 0 < k) {x y : Fix} {t s : ℝ} (hx : x.Holds i.b t) (hy : y.Holds i.b s)
    {r : Series} (e : series i k x y = some r) : AnalyticAt ℝ (under n d u) t ∧ r.size = k ∧ Series.Holds i.b r (stepped (under n d u) t s) := by
  unfold series at e
  simp only at e
  split at e
  · exact absurd e (by simp)
  rename_i c
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at c
  have size := fun p => Series.ofPoly_size k i.b p x y
  have hd := Series.ofPoly_spec k h.den hx hy
  have hu := Series.ofPoly_spec k h.und hx hy
  have hn := Series.ofPoly_spec k h.num hx hy
  have dp : 0 < polyVal d t := by
    have := Fix.pos_of_holds (hd 0 (by rw [size]; exact k0)) c.1; rwa [coeff_stepped_zero] at this
  have up : 0 < polyVal u t := by
    have := Fix.pos_of_holds (Fix.holds_sqrt (hu 0 (by rw [size]; exact k0))) c.2
    rw [coeff_stepped_zero] at this; exact Real.sqrt_pos.1 this
  have na := polyVal_analytic n t; have da := polyVal_analytic d t; have ua := polyVal_analytic u t
  have qa : AnalyticAt ℝ (fun t => polyVal n t / polyVal d t) t := na.div da dp.ne'
  have sa := sqrt_analytic ua up
  have q : stepped (polyVal n) t s = stepped (polyVal d) t s * stepped (fun t => polyVal n t / polyVal d t) t s := by
    rw [← stepped_mul s da qa, stepped, stepped, taylor_congr]
    filter_upwards [da.continuousAt.eventually (lt_mem_nhds dp)] with t ht
    field_simp
  have w : stepped (polyVal u) t s = stepped (fun t => √(polyVal u t)) t s * stepped (fun t => √(polyVal u t)) t s := by
    rw [← stepped_mul s sa sa, stepped, stepped, taylor_congr]
    filter_upwards [ua.continuousAt.eventually (lt_mem_nhds up)] with t ht
    exact (Real.mul_self_sqrt ht.le).symm
  have dv := Series.div_spec hn hd (by rw [size, size]) q c.1
  have sq := Series.sqrt_spec hu (by rw [size]; exact k0) w (by rw [coeff_stepped_zero]; positivity) c.2
  rw [size] at dv sq
  have e := Option.some.inj e
  refine ⟨qa.mul sa, ?_, ?_⟩
  · rw [← e]; simp [Series.mul, dv.1]
  · rw [← e, show stepped (under n d u) t s = _ from stepped_mul s qa sa]
    exact Series.mul_spec dv.2 sq.2 (by rw [dv.1, sq.1])

theorem once_spec {k : ℕ} (k0 : 0 < k) (fine : ℤ) {a b : ℚ} (ab : a < b) (h : Fits i n d u a b) {v : Fix}
    (e : once i k fine a b = some v) : v.Holds i.b (∫ t in (a : ℝ)..b, under n d u t) := by
  obtain ⟨s, es, e⟩ := Option.bind_eq_some_iff.1 e
  simp only at e
  split at e
  · exact absurd e (by simp)
  obtain ⟨r, er, e⟩ := Option.bind_eq_some_iff.1 e
  obtain rfl := Option.some.inj e
  have ab' : (a : ℝ) < b := by exact_mod_cast ab
  have hs := Fix.holds_ofRat (b := i.b) ((b - a) / 2)
  have hm := Fix.holds_ofRat (b := i.b) ((a + b) / 2)
  have span : ∀ t ∈ Icc (a : ℝ) b, (Fix.ofIv i.b ⟨a, b⟩).Holds i.b t := fun t ht => Fix.holds_ofIv ht
  have l : (((a + b) / 2 : ℚ) : ℝ) - (((b - a) / 2 : ℚ) : ℝ) = a := by push_cast; ring
  have g : (((a + b) / 2 : ℚ) : ℝ) + (((b - a) / 2 : ℚ) : ℝ) = b := by push_cast; ring
  have p := Fix.two_pos i.b
  have all := fun t (ht : t ∈ Icc (a : ℝ) b) => series_spec h (by omega) (span t ht) hs es
  have size : s.size = 2 * k + 1 := (all a ⟨le_rfl, ab'.le⟩).2.1
  obtain ⟨c, c1, c2, e⟩ := span_integral (f := under n d u) (m := ((a + b) / 2 : ℚ)) (h := ((b - a) / 2 : ℚ))
    (l := (s[2 * k]!).lo / 2 ^ i.b) (u := (s[2 * k]!).hi / 2 ^ i.b) k0 (by push_cast; linarith)
    (by rw [l, g]; exact fun t ht => (all t ht).1)
    (by
      rw [l, g]; intro t ht
      have := (all t ht).2.2 (2 * k) (by omega)
      exact ⟨(div_le_iff₀ p).2 this.1, (le_div_iff₀ p).2 this.2⟩)
  rw [l, g] at e
  rw [e]
  obtain ⟨_, size', hr⟩ := series_spec h (by omega) hm hs er
  have step : ∀ j : ℕ, (Fix.ofRat i.b (2 * ((b - a) / 2) / (2 * j + 1 : ℕ))).Holds i.b (2 * (((b - a) / 2 : ℚ) : ℝ) / (2 * j + 1)) := fun j => by
    have := Fix.holds_ofRat (b := i.b) (2 * ((b - a) / 2) / (2 * j + 1 : ℕ)); push_cast at this ⊢; exact this
  exact Series.sum_spec k (fun j hj => Fix.holds_mul (hr (2 * j) (by omega)) (step j))
    (Fix.holds_mul ⟨(div_le_iff₀ p).1 c1, (le_div_iff₀ p).1 c2⟩ (step k))

theorem between_spec {k : ℕ} (k0 : 0 < k) (fine : ℤ) : ∀ (fuel : ℕ) {a b : ℚ}, a < b → Fits i n d u a b →
    (between i k fine fuel a b).Holds i.b (∫ t in (a : ℝ)..b, under n d u t) := by
  have all : ∀ {a b : ℚ}, a < b → Fits i n d u a b →
      (rough i (Fix.ofIv i.b ⟨a, b⟩) (Fix.ofRat i.b (b - a))).Holds i.b (∫ t in (a : ℝ)..b, under n d u t) := fun {a b} ab h =>
    rough_spec h (by exact_mod_cast ab.le) (fun t ht => Fix.holds_ofIv ht)
      (by have := Fix.holds_ofRat (b := i.b) (b - a); push_cast at this; exact this)
  intro fuel
  induction fuel with
  | zero =>
    intro a b ab h
    unfold between; simp only
    split_ifs
    · exact all ab h
    cases e : once i k fine a b with
    | some v => exact once_spec k0 fine ab h e
    | none => exact all ab h
  | succ fuel ih =>
    intro a b ab h
    unfold between; simp only
    split_ifs
    · exact all ab h
    cases e : once i k fine a b with
    | some v => exact once_spec k0 fine ab h e
    | none =>
      have l : a < (a + b) / 2 := by linarith
      have g : (a + b) / 2 < b := by linarith
      have l' : (a : ℝ) ≤ ((a + b) / 2 : ℚ) := by exact_mod_cast l.le
      have g' : (((a + b) / 2 : ℚ) : ℝ) ≤ b := by exact_mod_cast g.le
      have h1 := h.sub le_rfl g'; have h2 := h.sub l' le_rfl
      rw [← integral_add_adjacent_intervals (h1.integrable l') (h2.integrable g')]
      exact Fix.holds_add (ih l h1) (ih g h2)

/-- Where `n` halvings reach the peak that `low` allows, `3 n` bits do not round `low` down to zero. -/
theorem told_of_reaches {low : ℚ} {n : ℕ} (h : reaches n low = true) : 0 < (Fix.ofRat (3 * n) low).lo := by
  have h : 1 ≤ low * (4 ^ n : ℕ) := of_decide_eq_true h
  have p : (0 : ℚ) < (4 ^ n : ℕ) := by positivity
  have l : 0 < low := pos_of_mul_pos_left (one_pos.trans_le h) p.le
  have e : (4 ^ n : ℕ) ≤ 2 ^ (3 * n) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) n
  refine Int.add_one_le_iff.1 (Rat.le_floor_iff.2 ?_)
  push_cast
  calc (1 : ℚ) ≤ low * (4 ^ n : ℕ) := h
    _ ≤ low * (2 ^ (3 * n) : ℕ) := mul_le_mul_of_nonneg_left (by exact_mod_cast e) l.le
    _ = _ := by push_cast; rfl

/-- `extra low` bits do not round a positive number `low` down to zero, and nor do more. -/
theorem told_extra {low : ℚ} (h : 0 < low) (m : ℕ) : 0 < (Fix.ofRat (m + extra low) low).lo := by
  have up : 1 / low ≤ ((1 / low).ceil.toNat : ℚ) :=
    Rat.le_ceil.trans (by exact_mod_cast Int.self_le_toNat (1 / low).ceil)
  have k : (1 / low).ceil.toNat ≤ 2 ^ (m + extra low) :=
    Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _))
  refine Int.add_one_le_iff.1 (Rat.le_floor_iff.2 ?_)
  push_cast
  calc (1 : ℚ) = low * (1 / low) := by field_simp
    _ ≤ low * (2 ^ (m + extra low) : ℕ) := mul_le_mul_of_nonneg_left (up.trans (by exact_mod_cast k)) h.le
    _ = _ := by push_cast; rfl

/-- The enclosure contains the integral, at any number of bits, wherever the denominator stays above a positive
number. -/
theorem enclose_spec (m : ℕ) {n' d' u' : List Iv} {low : ℚ} {lo hi : Iv} (hn : List.Forall₂ Iv.Holds n' n) (hd : List.Forall₂ Iv.Holds d' d)
    (hu : List.Forall₂ Iv.Holds u' u) (ha : lo.Holds a) (hb : hi.Holds b) (ab : a ≤ b) (pos : 0 < low)
    (hl : ∀ t ∈ Icc a b, (low : ℝ) ≤ polyVal d t) : (enclose m n' d' u' low lo hi).Holds (∫ t in a..b, under n d u t) := by
  unfold enclose
  simp only
  set w := if reaches m low then 3 * m else 3 * m + extra low with hw
  have told : 0 < (Fix.ofRat w low).lo := by
    rw [hw]; split
    · next c => exact told_of_reaches c
    · exact told_extra pos _
  have of : ∀ {p : List Iv} {q : List ℝ}, List.Forall₂ Iv.Holds p q → List.Forall₂ (Fix.Holds w) (p.map (Fix.ofIv w)) q :=
    fun h => List.forall₂_map_left_iff.2 (h.imp fun _ _ => Fix.holds_ofIv)
  have h : Fits ⟨w, n'.map (Fix.ofIv w), d'.map (Fix.ofIv w), u'.map (Fix.ofIv w), (Fix.ofRat w low).lo⟩ n d u a b :=
    ⟨of hn, of hd, of hu, told, fun t ht => (Fix.holds_ofRat low).1.trans (mul_le_mul_of_nonneg_right (hl t ht) (Fix.two_pos _).le)⟩
  have part : ∀ {x : Iv} {a' b' : ℝ}, a ≤ a' → b' ≤ b → a' ≤ b' → (x.lo : ℝ) ≤ a' → b' ≤ x.hi →
      (rough ⟨w, n'.map (Fix.ofIv w), d'.map (Fix.ofIv w), u'.map (Fix.ofIv w), (Fix.ofRat w low).lo⟩
        (Fix.ofIv w x) (Fix.ofIv w ⟨0, x.hi - x.lo⟩)).Holds w (∫ t in a'..b', under n d u t) := fun h1 h2 h3 h4 h5 =>
    rough_spec (h.sub h1 h2) h3 (fun t ht => Fix.holds_ofIv ⟨h4.trans ht.1, ht.2.trans h5⟩)
      (Fix.holds_ofIv ⟨by push_cast; linarith, by push_cast; linarith⟩)
  apply Fix.holds_toIv
  split
  · exact part le_rfl le_rfl ab ha.1 hb.2
  · rename_i c
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at c
    have c := not_le.1 c.2
    have c' : (lo.hi : ℝ) < hi.lo := by exact_mod_cast c
    have ha1 := ha.1; have ha2 := ha.2; have hb1 := hb.1; have hb2 := hb.2
    have i1 := (h.sub le_rfl (by linarith : (lo.hi : ℝ) ≤ b)).integrable ha2
    have i2 := (h.sub ha2 hb1).integrable c'.le
    have i3 := (h.sub (by linarith : a ≤ (hi.lo : ℝ)) le_rfl).integrable hb1
    have e : ∫ t in a..b, under n d u t = (∫ t in (lo.hi : ℝ)..hi.lo, under n d u t) + (∫ t in a..lo.hi, under n d u t) +
        ∫ t in (hi.lo : ℝ)..b, under n d u t := by
      rw [← integral_add_adjacent_intervals (i1.trans i2) i3, ← integral_add_adjacent_intervals i1 i2]; ring
    rw [e]
    exact Fix.holds_add (Fix.holds_add (between_spec (by omega) _ m c (h.sub ha2 hb1)) (part le_rfl (by linarith) ha2 ha1 le_rfl))
      (part (by linarith) le_rfl hb1 le_rfl hb2)

end Integral
end LeanKernel
