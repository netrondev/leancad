import Proofs.ValZero
import Proofs.Roots
import Proofs.Nested

/-!
# The sign of a measure

This file proves that `Val.sign?` gives the sign of a measure wherever it gives one. An enclosure that excludes zero
gives the sign of every number in it (`Iv.signOf_spec`), `Surd.sign` decides exactly the sign of a number times a power
of `π` (`Surd.sign_spec`), and `Val.isZero` decides zero exactly (`Proofs.ValZero`). Where none of these decides the sign,
`Val.sign?` gives none.

## Main statements

* `LeanKernel.Val.sign?_spec`: the sign that `Val.sign?` gives is the sign of the measure.

## Tags

sign, measure, enclosure, exact arithmetic
-/

namespace LeanKernel.Val

/-- Where `Val.sign?` gives a sign for a well-formed measure, it is the sign of its value. -/
theorem sign?_spec {a : Val} (h : a.Fit) (told : ∀ k ∈ [1, 3, 9], a.Told (k * Iv.bits)) {s : ℤ}
    (e : a.sign? = some s) : (SignType.sign a.val : ℤ) = s := by
  unfold sign? at e
  cases c : a.enclose.signOf with
  | some t =>
    rw [c] at e
    obtain rfl := Option.some.inj e
    exact Iv.signOf_spec (enclose_spec h told) c
  | none =>
    rw [c] at e
    simp only at e
    split at e
    · next k d hd =>
      obtain rfl := Option.some.inj e
      have hv : a.val = d.val * Real.pi ^ k := by simp [val, hd, total, Mono.val]
      have hf : d.Fit := (h (⟨k, [], []⟩, d) (by rw [hd]; exact List.mem_singleton_self _)).1
      rw [hv, sign_mul, sign_pos (pow_pos Real.pi_pos k), mul_one]
      exact (Surd.sign_spec hf).symm
    · split_ifs at e with z
      obtain rfl := Option.some.inj e
      rw [isZero_spec h z]
      simp

end LeanKernel.Val
