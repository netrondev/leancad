/-
Which side of a surface a point is on, in floating point where that tells it: each number is kept
with how far off it may be, and a sign is taken only from one clear of that. Where none is, the
exact numbers are asked, so an answer is always theirs.
-/
import LeanKernel.Solid
import LeanKernel.Trace
namespace LeanKernel
open scoped FloatConst

/-- A float and the most it may be off by. -/
structure Sure where
  v : Float
  off : Float

namespace Sure
/-- Twice what one rounding is of a number, so that the roundings of `off` itself are in it. -/
def ulp : Float := 2.220446049250313e-16

/-- A constant made by `Surd.float`: that rounds each term by no more than five times and their sum
by as many as there are, of sizes no more than twice the whole; for up to 60 terms that is within `2^-46`. -/
def of (c : Float) : Sure := ⟨c, c.abs * (64 * ulp)⟩

instance : Arith Sure where
  add a b := let v := a.v + b.v; ⟨v, a.off + b.off + v.abs * ulp⟩
  sub a b := let v := a.v - b.v; ⟨v, a.off + b.off + v.abs * ulp⟩
  mul a b := let v := a.v * b.v; ⟨v, a.v.abs * b.off + b.v.abs * a.off + a.off * b.off + v.abs * ulp⟩
  of c := of (Surd.float c)

/-- (Twice `off`, for the roundings that made it. What is no number tells nothing.) -/
def sign (a : Sure) : Option Int := if a.v > 2 * a.off then some 1 else if a.v < -(2 * a.off) then some (-1) else none
end Sure

/-- `Surf.side`, its numbers got ready once for however many points. -/
def Surf.judge (s : Surf) : P3 → Int :=
  let held := s.held
  let poly := fun (p : V3 Sure) => (held.poly Sure.of p).sign
  let all := fun (a : P3) => (V3.of a : V3 Sure)
  let sure : V3 Sure → Option Int := match s with
    | .cone c a _ => let c := all c; let a := all a
      fun p => do if (← (a.dot (p - c)).sign) < 0 then some 1 else poly p
    | .torus c _ R r => let c := all c; let k : Sure := Arith.of (R * R - r * r); let lemon := R.sign < 0
      fun p => do
        let w := p - c
        let twice ← (w.dot w + k).sign
        if lemon then (if twice < 0 then (poly p).map (- ·) else some 1) else if twice < 0 then some (-1) else poly p
    | _ => poly
  fun p => (sure (all p)).getD (s.side p)

/-- `Solid.holds`, got ready once for however many points. -/
def Solid.judge : Solid → P3 → Bool
  | .prim sides _ =>
    let l := sides.map fun (s, flip) => (s.judge, flip)
    fun p => l.all fun (side, flip) => if flip then side p ≥ 0 else side p ≤ 0
  | .union a b => let a := a.judge; let b := b.judge; fun p => a p || b p
  | .inter a b => let a := a.judge; let b := b.judge; fun p => a p && b p
  | .diff a b => let a := a.judge; let b := b.judge; fun p => a p && !b p

end LeanKernel
