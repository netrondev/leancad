/-
Where along an edge a face of a moving body goes along itself, counted.

The face goes out at a place as fast as the line square to it there goes along itself: six numbers of that line by the six of
how the body goes then (`line`). So over a part of an edge where the line is told by polynomials that rate is one polynomial, and its
parts by Bernstein's polynomials tell how often it changes sides: never, if they are all on one side (`nonneg`, `neg`), and once, if they
go over once (`once`). Else each half of it is asked, whose own parts are means of these (`low`, `high`). This is what `Bound.outs` and
`turnsIn` in `LeanKernel/Fill.lean` count by, so no two such places are missed for lying close together.
-/
import Mathlib

namespace Turns
open Finset

/-- How fast `p` goes along `n` on a body that goes by `v` at `c` and turns by `o`. -/
theorem line (n p c v o : Fin 3 → ℝ) :
    n ⬝ᵥ (v + crossProduct o (p - c)) = n ⬝ᵥ v + crossProduct (p - c) n ⬝ᵥ o := by
  simp only [dotProduct, crossProduct, Fin.sum_univ_three, LinearMap.mk₂_apply, Pi.add_apply, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- What parts by Bernstein's polynomials of degree `n` come to. -/
noncomputable def bern (n : ℕ) (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), c k * (x ^ k * (1 - x) ^ (n - k) * n.choose k)

variable {n : ℕ} {c : ℕ → ℝ} {x y : ℝ}

theorem nonneg (h : ∀ k ≤ n, 0 ≤ c k) (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ bern n c x :=
  sum_nonneg fun k hk => mul_nonneg (h k (Nat.lt_succ_iff.1 (mem_range.1 hk)))
    (mul_nonneg (mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.2 hx.2) _)) (Nat.cast_nonneg _))

/-- They come to one where each is one. -/
theorem one : bern n (fun _ => 1) x = 1 := by
  simp only [bern, one_mul, ← add_pow, add_sub_cancel, one_pow]

theorem neg (h : ∀ k ≤ n, c k < 0) (hx : x ∈ Set.Icc (0 : ℝ) 1) : bern n c x < 0 := by
  -- Below zero by at least the least of them.
  obtain ⟨m, hm, most⟩ := exists_max_image (range (n + 1)) c ⟨0, by simp⟩
  have : 0 ≤ bern n (fun k => c m - c k) x :=
    nonneg (fun k hk => sub_nonneg.2 (most k (mem_range.2 (Nat.lt_succ_iff.2 hk)))) hx
  have split : bern n (fun k => c m - c k) x = c m * bern n (fun _ => 1) x - bern n c x := by
    simp only [bern, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun k _ => by ring
  rw [split, one, mul_one] at this
  linarith [h m (Nat.lt_succ_iff.1 (mem_range.1 hm))]

/-- Where the parts go from below zero to not below it once, so does what they come to: once it is there, it stays. -/
theorem once {m : ℕ} (hm : m ≤ n) (below : ∀ k < m, c k < 0) (above : ∀ k, m ≤ k → k ≤ n → 0 ≤ c k)
    (x0 : 0 ≤ x) (xy : x < y) (y1 : y ≤ 1) (h : 0 ≤ bern n c x) : 0 ≤ bern n c y := by
  have y0 : 0 < y := lt_of_le_of_lt x0 xy
  rcases Nat.eq_zero_or_pos m with rfl | pos
  · exact nonneg (fun k hk => above k (Nat.zero_le k) hk) ⟨y0.le, y1⟩
  have x1 : 0 < 1 - x := sub_pos.2 (lt_of_lt_of_le xy y1)
  have y1 : 0 ≤ 1 - y := sub_nonneg.2 y1
  have x0 : 0 < x := by
    -- (At the beginning it is the first part.)
    refine lt_of_le_of_ne x0 fun e => absurd h (not_le.2 ?_)
    subst e
    have : bern n c 0 = c 0 := by
      rw [bern, sum_eq_single 0 (fun k _ hk => by simp [zero_pow hk]) (by simp)]; simp
    rw [this]; exact below 0 pos
  -- Each part counts the more against the one it goes over at, the further on.
  have cross : x * (1 - y) ≤ y * (1 - x) := by nlinarith
  have each : ∀ k ∈ range (n + 1), c k * (x ^ k * (1 - x) ^ (n - k) * n.choose k) * (y ^ m * (1 - y) ^ (n - m)) ≤
      c k * (y ^ k * (1 - y) ^ (n - k) * n.choose k) * (x ^ m * (1 - x) ^ (n - m)) := by
    intro k hk
    have hk : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
    have ch : (0 : ℝ) ≤ n.choose k := Nat.cast_nonneg _
    rcases Nat.lt_or_ge k m with lt | ge
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt lt
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hm
      have le := pow_le_pow_left₀ (mul_nonneg x0.le y1) cross (d + 1)
      have a : k + d + 1 + e - k = (d + 1) + e := by omega
      have b : k + d + 1 + e - (k + d + 1) = e := by omega
      rw [a, b]
      have f : 0 ≤ (x * y) ^ k * ((1 - x) * (1 - y)) ^ e * (k + d + 1 + e).choose k := by positivity
      have := mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left le f) (below k lt).le
      simp only [mul_pow, pow_add, pow_one] at this ⊢
      nlinarith [this]
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ge
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hk
      have le := pow_le_pow_left₀ (mul_nonneg x0.le y1) cross d
      have a : m + d + e - (m + d) = e := by omega
      have b : m + d + e - m = d + e := by omega
      rw [a, b]
      have f : 0 ≤ (x * y) ^ m * ((1 - x) * (1 - y)) ^ e * (m + d + e).choose (m + d) := by positivity
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left le f) (above (m + d) ge hk)
      simp only [mul_pow, pow_add] at this ⊢
      nlinarith [this]
  have all := sum_le_sum each
  rw [← sum_mul, ← sum_mul] at all
  have lo : 0 ≤ bern n c x * (y ^ m * (1 - y) ^ (n - m)) := by positivity
  exact nonneg_of_mul_nonneg_left (lo.trans all) (by positivity)

/-! ### The parts of each half -/

/-- The parts from the second on. -/
def next : Module.End ℝ (ℕ → ℝ) where
  toFun c k := c (k + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The means of each two next to each other. -/
noncomputable def means : Module.End ℝ (ℕ → ℝ) := (1 / 2 : ℝ) • (1 + next)

theorem next_pow (k i : ℕ) : (next ^ k) c i = c (i + k) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact (ih (i + 1)).trans (by congr 1; omega)

theorem together {a b : Module.End ℝ (ℕ → ℝ)} (h : Commute a b) :
    bern n (fun k => (a ^ k * b ^ (n - k)) c 0) x = ((x • a + (1 - x) • b) ^ n) c 0 := by
  have times : ∀ (t : Module.End ℝ (ℕ → ℝ)) (m : ℕ), (t * (m : Module.End ℝ (ℕ → ℝ))) c 0 = m * t c 0 := fun t m => by
    rw [← nsmul_eq_mul', LinearMap.smul_apply, Pi.smul_apply, nsmul_eq_mul]
  rw [((h.smul_left x).smul_right (1 - x)).add_pow]
  simp only [bern, LinearMap.sum_apply, Finset.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [times, smul_pow, smul_pow, smul_mul_smul_comm, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- What some parts come to, as one operator's power. -/
theorem as_pow : bern n c x = ((x • next + (1 - x) • (1 : Module.End ℝ (ℕ → ℝ))) ^ n) c 0 := by
  rw [← together (Commute.one_right next)]
  simp only [one_pow, mul_one, next_pow, Nat.zero_add]

/-- The first half's: the first of the means, of the means of those, and so on. -/
theorem low : bern n (fun k => (means ^ k) c 0) x = bern n c (x / 2) := by
  have := together (n := n) (c := c) (x := x) (Commute.one_right means)
  simp only [one_pow, mul_one] at this
  have same : x • means + (1 - x) • 1 = (x / 2) • next + (1 - x / 2) • 1 := by rw [means]; module
  rw [this, as_pow, same]

/-- The second half's: the last of each, from the last on. -/
theorem high : bern n (fun k => (means ^ (n - k)) c k) x = bern n c ((1 + x) / 2) := by
  have h : Commute next means := ((Commute.one_right next).add_right (Commute.refl next)).smul_right _
  have := together (n := n) (c := c) (x := x) h
  simp only [mul_apply_eq_comp, next_pow, Nat.zero_add] at this
  have same : x • next + (1 - x) • means = ((1 + x) / 2) • next + (1 - (1 + x) / 2) • 1 := by rw [means]; module
  rw [this, same, ← as_pow]

end Turns
