import LeanKernel.Val
import Proofs.Enclose
import Proofs.Swing

/-!
# Measures in closed form

This file proves that a measure in closed form has the value its terms give, that its sums and products are correct,
and that it lies in its enclosure.

## Main definitions

* `LeanKernel.Val.val`: the value of a closed form.
* `LeanKernel.Val.Fit`: every coefficient and every term of a closed form is fit.

## Main statements

* `LeanKernel.Val.add_spec`, `LeanKernel.Val.mul_spec`: sums and products of closed forms are correct.
* `LeanKernel.Val.encloseTo_spec`: a measure lies in its enclosure.
* `LeanKernel.Val.enclose_spec`: the enclosure used to decide signs contains the value.

## Tags

closed form, exact arithmetic, arc cosine, interval enclosure
-/

namespace LeanKernel.Val

theorem fit_one : (1 : Surd).Fit := Surd.fit_ofRat 1
theorem val_one : (1 : Surd).val = 1 := by rw [show (1 : Surd) = Surd.ofRat 1 from rfl, Surd.val_ofRat]; simp

/-- The value of an entry of `arcs`. It is the arc cosine of the number, or its inverse hyperbolic cosine when the
number is above 1. -/
noncomputable def arc (x : Surd) : ℝ := if 1 < x.val then Real.arcosh x.val else Real.arccos x.val

noncomputable def Mono.val (m : Mono) : ℝ := Real.pi ^ m.pow * (m.arcs.map arc).prod * (m.swings.map Swing.val).prod

/-- The sum of a list of terms. -/
noncomputable def total (l : List (Mono × Surd)) : ℝ := (l.map fun t => t.2.val * Mono.val t.1).sum

/-- The value of a closed form. -/
noncomputable def val (v : Val) : ℝ := total v.terms

/-- A term is fit when its arcs are of nonnegative numbers and its integrals between cosines are fit. -/
def Mono.Fit (m : Mono) : Prop := (∀ x ∈ m.arcs, x.Fit ∧ 0 ≤ x.val) ∧ ∀ x ∈ m.swings, x.Fit

/-- A closed form is fit when every coefficient in it is fit, and so is every term. -/
def Fit (v : Val) : Prop := ∀ t ∈ v.terms, t.2.Fit ∧ Mono.Fit t.1

theorem insert_spec (m : Mono) {c : Surd} (hc : c.Fit) (hm : Mono.Fit m) : ∀ {l : List (Mono × Surd)},
    Fit ⟨l⟩ → Fit ⟨insert m c l⟩ ∧ total (insert m c l) = c.val * Mono.val m + total l
  | [], _ => by
    rw [insert]
    split
    · rename_i z; rw [Surd.isZero_spec hc] at z; exact ⟨by simp [Fit], by simp [total, z]⟩
    · exact ⟨by simpa [Fit] using ⟨hc, hm⟩, by simp [total]⟩
  | (n, d) :: rest, h => by
    have hd : d.Fit := (h _ List.mem_cons_self).1
    have hr : Fit ⟨rest⟩ := fun t k => h t (List.mem_cons_of_mem _ k)
    have s := Surd.add_fit hc hd
    rw [insert]
    split
    · rename_i z; rw [Surd.isZero_spec hc] at z; exact ⟨h, by simp [z]⟩
    split
    · rename_i e; subst e
      split
      · rename_i z
        rw [Surd.isZero_spec s.1, Surd.val_add] at z
        refine ⟨hr, ?_⟩
        simp only [total, List.map_cons, List.sum_cons]; linear_combination (-Mono.val m) * z
      · refine ⟨fun t k => ?_, ?_⟩
        · rcases List.mem_cons.1 k with rfl | k
          · exact ⟨s.1, hm⟩
          · exact hr t k
        · simp only [total, List.map_cons, List.sum_cons, Surd.val_add]; ring
    split
    · refine ⟨fun t k => ?_, by simp [total]⟩
      rcases List.mem_cons.1 k with rfl | k
      · exact ⟨hc, hm⟩
      · exact h t k
    · have i := insert_spec m hc hm hr
      refine ⟨fun t k => ?_, ?_⟩
      · rcases List.mem_cons.1 k with rfl | k
        · exact h _ List.mem_cons_self
        · exact i.1 t k
      · have := i.2
        simp only [total, List.map_cons, List.sum_cons] at this ⊢; rw [this]; ring

theorem ofSurd_spec {c : Surd} (h : c.Fit) : Fit (ofSurd c) ∧ val (ofSurd c) = c.val := by
  have i := insert_spec ⟨0, [], []⟩ h (by simp [Mono.Fit]) (l := []) (by simp [Fit])
  exact ⟨i.1, i.2.trans (by simp [Mono.val, total])⟩

theorem pi_spec : Fit pi ∧ val pi = Real.pi :=
  ⟨by simpa [Fit, pi, Mono.Fit] using fit_one, by simp [val, total, pi, Mono.val, val_one]⟩

theorem add_spec {a b : Val} (ha : a.Fit) (hb : b.Fit) : (a + b).Fit ∧ (a + b).val = a.val + b.val := by
  obtain ⟨a⟩ := a
  change Fit ⟨a.foldr (fun t acc => insert t.1 t.2 acc) b.terms⟩ ∧
    total (a.foldr (fun t acc => insert t.1 t.2 acc) b.terms) = total a + total b.terms
  induction a with
  | nil => exact ⟨hb, by simp [total]⟩
  | cons t l ih =>
    have i := ih fun t k => ha t (List.mem_cons_of_mem _ k)
    have h := ha t List.mem_cons_self
    have k := insert_spec t.1 h.1 h.2 i.1
    refine ⟨k.1, k.2.trans ?_⟩
    rw [i.2]; simp only [total, List.map_cons, List.sum_cons]; ring

theorem neg_spec {a : Val} (ha : a.Fit) : (-a).Fit ∧ (-a).val = -a.val := by
  obtain ⟨a⟩ := a
  change Fit ⟨a.map fun t => (t.1, -t.2)⟩ ∧ total (a.map fun t => (t.1, -t.2)) = -total a
  constructor
  · intro t k
    obtain ⟨u, m, rfl⟩ := List.mem_map.1 k
    exact ⟨(Surd.neg_fit (ha u m).1).1, (ha u m).2⟩
  · clear ha
    induction a with
    | nil => simp [total]
    | cons t l ih => simp only [total, List.map_cons, List.sum_cons, Surd.val_neg] at ih ⊢; rw [ih]; ring

theorem sub_spec {a b : Val} (ha : a.Fit) (hb : b.Fit) : (a - b).Fit ∧ (a - b).val = a.val - b.val := by
  have n := neg_spec hb
  have s := add_spec ha n.1
  exact ⟨s.1, s.2.trans (by rw [n.2, sub_eq_add_neg])⟩

theorem mul_spec {a b : Val} (ha : a.Fit) (hb : b.Fit) : (a * b).Fit ∧ (a * b).val = a.val * b.val := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  change Fit ⟨a.foldr _ []⟩ ∧ total (a.foldr _ []) = total a * total b
  have row : ∀ (t : Mono × Surd), t.2.Fit → Mono.Fit t.1 → ∀ (l acc : List (Mono × Surd)), Fit ⟨l⟩ →
      Fit ⟨acc⟩ → Fit ⟨l.foldr (fun s acc => insert ⟨t.1.pow + s.1.pow, t.1.arcs ++ s.1.arcs, t.1.swings ++ s.1.swings⟩ (t.2 * s.2) acc) acc⟩ ∧
      total (l.foldr (fun s acc => insert ⟨t.1.pow + s.1.pow, t.1.arcs ++ s.1.arcs, t.1.swings ++ s.1.swings⟩ (t.2 * s.2) acc) acc) =
        t.2.val * Mono.val t.1 * total l + total acc := by
    intro t t1 t2 l acc hl hacc
    induction l with
    | nil => exact ⟨hacc, by simp [total]⟩
    | cons s l ih =>
      have i := ih fun t k => hl t (List.mem_cons_of_mem _ k)
      have h := hl s List.mem_cons_self
      have k := insert_spec ⟨t.1.pow + s.1.pow, t.1.arcs ++ s.1.arcs, t.1.swings ++ s.1.swings⟩ (Surd.mul_fit t1 h.1).1
        ⟨fun x m => (List.mem_append.1 m).elim (t2.1 x) (h.2.1 x), fun x m => (List.mem_append.1 m).elim (t2.2 x) (h.2.2 x)⟩ i.1
      refine ⟨k.1, k.2.trans ?_⟩
      rw [i.2, Surd.val_mul t1.real h.1.real]
      simp only [total, Mono.val, List.map_cons, List.sum_cons, List.map_append, List.prod_append, pow_add]; ring
  induction a with
  | nil => exact ⟨by simp [Fit], by simp [total]⟩
  | cons t l ih =>
    have i := ih fun t k => ha t (List.mem_cons_of_mem _ k)
    have h := ha t List.mem_cons_self
    have k := row t h.1 h.2 b _ hb i.1
    exact ⟨k.1, k.2.trans (by rw [i.2]; simp only [total, List.map_cons, List.sum_cons]; ring)⟩

theorem wide_spec {x : Surd} (h : x.Fit) : wide x = true ↔ 1 < x.val := by
  rw [wide, Surd.lt_spec fit_one h, val_one]

/-- `v.Told n` holds when `n` bits are enough for the integrals of `v`. -/
def Told (v : Val) (n : ℕ) : Prop := ∀ t ∈ v.terms, ∀ x ∈ t.1.swings, x.Told n

/-- A measure lies in its enclosure, at any number of bits that is enough to evaluate its integrals. -/
theorem encloseTo_spec (n : ℕ) {a : Val} (h : a.Fit) (told : a.Told n) : (a.encloseTo n).Holds a.val := by
  have ht : (if n = Iv.bits then Iv.pi else Iv.piTo n).Holds Real.pi := by split; exacts [Iv.pi_spec, Iv.piTo_spec n]
  unfold encloseTo
  simp only
  generalize (if n = Iv.bits then Iv.pi else Iv.piTo n) = turn at ht
  have pows : ∀ (l : List ℕ) (acc : Iv) (x : ℝ), acc.Holds x →
      (l.foldl (fun (acc : Iv) _ => acc.mul turn n) acc).Holds (x * Real.pi ^ l.length) := by
    intro l
    induction l with
    | nil => intro acc x hx; simpa using hx
    | cons _ l ih =>
      intro acc x hx
      have := ih _ _ (Iv.holds_mulTo n hx ht)
      rw [List.length_cons, pow_succ', ← mul_assoc]; exact this
  have arcs : ∀ (l : List Surd) (acc : Iv) (x : ℝ), (∀ y ∈ l, y.Fit ∧ 0 ≤ y.val) → acc.Holds x →
      (l.foldl (fun (acc : Iv) x => acc.mul
        (if wide x then Iv.acosh (Iv.ofSurd x n) n else Iv.acos (Iv.ofSurd x n) n) n) acc).Holds (x * (l.map arc).prod) := by
    intro l
    induction l with
    | nil => intro acc x _ hx; simpa using hx
    | cons y l ih =>
      intro acc x hl hx
      have hy := hl y List.mem_cons_self
      have s := Iv.ofSurd_spec n hy.1.real
      have one : (if wide y then Iv.acosh (Iv.ofSurd y n) n else Iv.acos (Iv.ofSurd y n) n).Holds (arc y) := by
        by_cases w : 1 < y.val
        · rw [ite_eq_left ((wide_spec hy.1).2 w), arc, ite_eq_left w]; exact Iv.acosh_spec n s w.le
        · rw [ite_eq_right (mt (wide_spec hy.1).1 w), arc, ite_eq_right w]; exact Iv.acos_spec n s hy.2 (not_lt.1 w)
      have := ih _ _ (fun y k => hl y (List.mem_cons_of_mem _ k)) (Iv.holds_mulTo n hx one)
      rw [List.map_cons, List.prod_cons, ← mul_assoc]; exact this
  have swings : ∀ (l : List Swing) (acc : Iv) (x : ℝ), (∀ y ∈ l, y.Fit ∧ y.Told n) → acc.Holds x →
      (l.foldl (fun (acc : Iv) x => acc.mul (x.enclose n) n) acc).Holds (x * (l.map Swing.val).prod) := by
    intro l
    induction l with
    | nil => intro acc x _ hx; simpa using hx
    | cons y l ih =>
      intro acc x hl hx
      have hy := hl y List.mem_cons_self
      have := ih _ _ (fun y k => hl y (List.mem_cons_of_mem _ k)) (Iv.holds_mulTo n hx (Swing.enclose_spec hy.1 hy.2))
      rw [List.map_cons, List.prod_cons, ← mul_assoc]; exact this
  obtain ⟨l⟩ := a
  suffices ∀ (l : List (Mono × Surd)) (acc : Iv) (x : ℝ), Fit ⟨l⟩ → Told ⟨l⟩ n → acc.Holds x →
      (l.foldl (fun acc (t : Mono × Surd) => acc + t.1.arcs.foldl (fun (acc : Iv) x => acc.mul
        (if wide x then Iv.acosh (Iv.ofSurd x n) n else Iv.acos (Iv.ofSurd x n) n) n)
          (t.1.swings.foldl (fun (acc : Iv) x => acc.mul (x.enclose n) n)
            ((List.range t.1.pow).foldl (fun (acc : Iv) _ => acc.mul turn n) (Iv.ofSurd t.2 n)))) acc).Holds (x + total l) by
    simpa [val] using this l (Iv.ofRat 0) 0 h told (by simpa using Iv.holds_ofRat 0)
  intro l
  induction l with
  | nil => intro acc x _ _ hx; simpa [total] using hx
  | cons t l ih =>
    intro acc x hl ht hx
    have h := hl t List.mem_cons_self
    have p := arcs t.1.arcs _ _ h.2.1 (swings t.1.swings _ _ (fun y k => ⟨h.2.2 y k, ht t List.mem_cons_self y k⟩)
      (pows (List.range t.1.pow) _ _ (Iv.ofSurd_spec n h.1.real)))
    have := ih _ _ (fun t k => hl t (List.mem_cons_of_mem _ k)) (fun t k => ht t (List.mem_cons_of_mem _ k)) (Iv.holds_add hx p)
    have e : x + total (t :: l) = x + t.2.val * Real.pi ^ (List.range t.1.pow).length * (t.1.swings.map Swing.val).prod * (t.1.arcs.map arc).prod + total l := by
      simp only [total, Mono.val, List.map_cons, List.sum_cons, List.length_range]; ring
    rw [e, List.foldl_cons]; exact this

/-- The enclosure that decides signs contains the value. Where it still contains zero, it does not decide the sign:
`Val.sign?` then decides it only where exact arithmetic does (`Proofs.ValSign`). -/
theorem enclose_spec {a : Val} (h : a.Fit) (told : ∀ k ∈ [1, 3, 9], a.Told (k * Iv.bits)) : a.enclose.Holds a.val := by
  unfold enclose
  simp only
  split
  · exact encloseTo_spec _ h (by simpa using told 1 (by simp))
  · rename_i b
    cases e : ([3, 9] : List ℕ).findSome? _ with
    | none => exact encloseTo_spec _ h (by simpa using told 1 (by simp))
    | some y =>
      obtain ⟨k, hk, f⟩ := List.exists_of_findSome?_eq_some e
      split at f
      · exact absurd f (by simp)
      · rw [← Option.some.inj f]; exact encloseTo_spec _ h (told k (List.mem_cons_of_mem _ hk))

end LeanKernel.Val
