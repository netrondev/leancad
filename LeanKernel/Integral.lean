import LeanKernel.Interval

/-!
# Definite integrals as numbers

In this file we treat a definite integral as a number. Examples are the length of an ellipse and the area of what two
surfaces cross in, which no sum of roots, arcs and logarithms expresses. We store such a number as its definition, and
enclose it to as many bits as requested.

## Main definitions

* `LeanKernel.Fix`: an enclosure in integer multiples of a power of two.
* `LeanKernel.Series`: the first coefficients of a power series.
* `LeanKernel.Integral.enclose`: an enclosure of an integral to a given number of bits.
* `LeanKernel.Integral.reaches`: whether that many halvings come down to an integrand's narrowest peak.
* `LeanKernel.Swing`: an elliptic integral in the cosine of an angle.
* `LeanKernel.Swing.reaches`: the same test for such an integral.

## Tags

definite integral, elliptic integral, enclosure, power series
-/

namespace LeanKernel

/-- An enclosure in integer multiples of `2⁻ᵇ`, with `b` the same for all operands. So there is no fraction to reduce
to lowest terms after each step. -/
structure Fix where
  lo : Int
  hi : Int
deriving Inhabited

namespace Fix
def ofIv (b : Nat) (x : Iv) : Fix := ⟨(x.lo * (2 ^ b : Nat)).floor, (x.hi * (2 ^ b : Nat)).ceil⟩
def toIv (b : Nat) (x : Fix) : Iv := ⟨mkRat x.lo (2 ^ b), mkRat x.hi (2 ^ b)⟩
def ofRat (b : Nat) (q : Rat) : Fix := ofIv b (Iv.ofRat q)
/-- `up x b` is `x` divided by `2ᵇ`, rounded up. -/
def up (x : Int) (b : Nat) : Int := -((-x) >>> b)
instance : Add Fix := ⟨fun x y => ⟨x.lo + y.lo, x.hi + y.hi⟩⟩
instance : Sub Fix := ⟨fun x y => ⟨x.lo - y.hi, x.hi - y.lo⟩⟩
def mul (b : Nat) (x y : Fix) : Fix :=
  let p := x.lo * y.lo; let q := x.lo * y.hi; let r := x.hi * y.lo; let s := x.hi * y.hi
  ⟨(min (min p q) (min r s)) >>> b, up (max (max p q) (max r s)) b⟩
/-- The reciprocal of a positive enclosure. -/
def inv (b : Nat) (x : Fix) : Fix := ⟨2 ^ (2 * b) / x.hi, -(-(2 ^ (2 * b)) / x.lo)⟩
/-- The square root of an enclosure, with negative values taken as zero. -/
def sqrt (b : Nat) (x : Fix) : Fix := ⟨Flat.isqrt (x.lo.toNat <<< b), Flat.isqrt (x.hi.toNat <<< b) + 1⟩
end Fix

/-- The first coefficients of a function's power series about a point, or about every point of an interval, in steps
of a given length. These are the coefficients of `f (x + h s)` in `s`, so that none is large where the function itself
changes quickly. -/
abbrev Series := Array Fix

namespace Series
/-- `ofPoly k b p x h` is the polynomial `p` about `x` in steps of `h`, to `k` coefficients. -/
def ofPoly (k b : Nat) (p : List Fix) (x h : Fix) : Series :=
  p.foldr (init := Array.replicate k ⟨0, 0⟩) fun c s =>
    Array.ofFn (n := k) fun i => (s[i.val]!).mul b x + if i.val = 0 then c else (s[i.val - 1]!).mul b h

/-- `cross b x y k i₀ n` is `Σ x i · y (k - i)` over `n` of the `i` from `i₀` on. -/
def cross (b : Nat) (x y : Series) (k i₀ n : Nat) : Fix :=
  (List.range n).foldl (fun (s : Fix) i => s + (x[i₀ + i]!).mul b (y[k - (i₀ + i)]!)) ⟨0, 0⟩

def mul (b : Nat) (x y : Series) : Series := Array.ofFn (n := x.size) fun k => cross b x y k 0 (k + 1)

/-- `div b x y` is `x / y`, where the first coefficient of `y` is positive. The equation `x k = Σ y i · c (k - i)`
gives each coefficient of the quotient `c` in turn. -/
def div (b : Nat) (x y : Series) : Series :=
  let one := (y[0]!).inv b
  (List.range x.size).foldl (fun (c : Series) k => c.push ((x[k]! - cross b y c k 1 k).mul b one)) #[]

/-- `sqrt b x` is the square root of `x`, whose first coefficient is positive. The equation `x k = Σ c i · c (k - i)`
gives each coefficient of the root `c` in turn. -/
def sqrt (b : Nat) (x : Series) : Series :=
  let r := (x[0]!).sqrt b
  let half := (r + r).inv b
  (List.range (x.size - 1)).foldl (fun (c : Series) j => c.push ((x[j + 1]! - cross b c c (j + 1) 1 j).mul b half)) #[r]
end Series

namespace Integral

/-- The polynomials of an integral and the lower bound of its denominator, as far as they are known in integer
multiples of `2⁻ᵇ`. -/
structure Known where
  b : Nat
  num : List Fix
  den : List Fix
  under : List Fix
  low : Int

/-- `rough i x long` is an enclosure of the integral over part of an interval, of length `long`. It comes from how
large the integrand gets there. -/
def rough (i : Known) (x long : Fix) : Fix :=
  let at_ := fun (p : List Fix) => (Series.ofPoly 1 i.b p x ⟨0, 0⟩)[0]!
  let d := max i.low (at_ i.den).lo
  (((at_ i.num).mul i.b ⟨0, (Fix.inv i.b ⟨d, d⟩).hi⟩).mul i.b ((at_ i.under).sqrt i.b)).mul i.b long

/-- `series i k x h` is the power series of the integrand about each point of `x` in steps of `h`, where nothing there
reaches zero. -/
def series (i : Known) (k : Nat) (x h : Fix) : Option Series :=
  let d := Series.ofPoly k i.b i.den x h; let u := Series.ofPoly k i.b i.under x h
  if d[0]!.lo ≤ 0 || (u[0]!.sqrt i.b).lo ≤ 0 then none else
    some (Series.mul i.b (Series.div i.b (Series.ofPoly k i.b i.num x h) d) (u.sqrt i.b))

/-- `once i k fine a b` is an enclosure of the integral between the rationals `a` and `b` from one power series, if
that is within `fine`. About the midpoint `m` it is `Σ 2 h / (i + 1) · cᵢ` over the even `i`, with `h` half the
interval's length and `cᵢ` the series about `m` in steps of `h`. The remainder is the next even term, with `cᵢ` taken
about some point of the interval. -/
def once (i : Known) (k : Nat) (fine : Int) (a b : Rat) : Option Fix := do
  let h := (b - a) / 2; let step := Fix.ofRat i.b h
  let over := fun (c : Fix) (j : Nat) => c.mul i.b (Fix.ofRat i.b (2 * h / (2 * j + 1 : Nat)))
  let wide ← series i (2 * k + 1) (Fix.ofIv i.b ⟨a, b⟩) step
  let last := over wide[2 * k]! k
  if last.hi - last.lo > fine then none else
    let s ← series i (2 * k) (Fix.ofRat i.b ((a + b) / 2)) step
    some ((List.range k).foldl (fun (s' : Fix) j => s' + over s[2 * j]! j) last)

/-- `between i k fine fuel a b` is the same enclosure, to within about `fine` for each interval. Where one series
doesn't get that close, or the root reaches zero, the interval is halved, until the bound on the integrand there is
tight enough. -/
def between (i : Known) (k : Nat) (fine : Int) (fuel : Nat) (a b : Rat) : Fix :=
  let all := rough i (Fix.ofIv i.b ⟨a, b⟩) (Fix.ofRat i.b (b - a))
  if all.hi - all.lo ≤ fine then all else
    (once i k fine a b).getD <| match fuel with
      | 0 => all
      | fuel + 1 => between i k fine fuel a ((a + b) / 2) + between i k fine fuel ((a + b) / 2) b

/-- `reaches n low` holds when halving an interval of length one `n` times makes it no longer than `√low`. A
denominator that falls to `low` like `low + t²` gives the integrand a peak about that wide. -/
def reaches (n : Nat) (low : Rat) : Bool := 1 ≤ low * (4 ^ n : Nat)

/-- `extra low` is a number of bits after the binary point that a positive number `low` is not rounded down to zero
at. -/
def extra (low : Rat) : Nat := (1 / low).ceil.toNat.log2 + 1

/-- `enclose n num den under low lo hi` is an enclosure of `∫ num / den · √under dt` from `lo` to `hi`, whatever `n`
is. There `den` is nowhere below `low`, and `low` is positive.

Where `n` halvings reach a peak as narrow as `low` allows, the enclosure is to about `n` bits. Everything is computed to
three times as many bits, since a root near zero has half the bits of its argument. Where they do not, no interval is
halved, since the one with the peak would still leave more undecided than the others together. The enclosure is then the
bound from the integrand's size, with the bits that keep `low` above zero. It is wide, but it holds the integral. -/
def enclose (n : Nat) (num den under : List Iv) (low : Rat) (lo hi : Iv) : Iv :=
  let near := reaches n low
  let b := if near then 3 * n else 3 * n + extra low
  let of := fun (l : List Iv) => l.map (Fix.ofIv b)
  let known : Known := ⟨b, of num, of den, of under, (Fix.ofRat b low).lo⟩
  -- An end that is not rational lies between two rationals. We add what is between those, and no more than all there
  -- is to either.
  let part := fun (x : Iv) => rough known (Fix.ofIv b x) (Fix.ofIv b ⟨0, x.hi - x.lo⟩)
  Fix.toIv b <| if !near || lo.hi ≥ hi.lo then part ⟨lo.lo, hi.hi⟩ else
    between known (n / 8 + 1) (2 ^ (b - n)) n lo.hi hi.lo + part lo + part hi

end Integral

/-- The factor that the root is multiplied by. It is 1, the cosine `s`, its square, or `1 / (s + k)` with `k` greater
than 1. -/
inductive Weight where
  | one
  | cos
  | square
  | over (k : Surd)
deriving BEq, DecidableEq, Repr, Inhabited

/-- The integral `∫ √(p s² + q s + r) dθ` with `s = cos θ`, over the angles between 0 and `π` with `s` from `lo` to
`hi`, times a weight. It is an elliptic integral, which can't be written as a sum of the other numbers here. -/
structure Swing where
  weight : Weight
  p : Surd
  q : Surd
  r : Surd
  lo : Surd
  hi : Surd
deriving BEq, DecidableEq, Repr, Inhabited

namespace Swing

/-- `tangent s m` encloses the tangent of half the angle whose cosine is `s`, with `m` bits. -/
def tangent (s : Surd) (m : Nat) : Iv := (Iv.ofSurd ((1 - s) / (1 + s)) m).sqrtOfSquare m

/-- `least k n s` is a positive number that `(1 + t²) (k - 1 + (k + 1) t²)` is nowhere below, for `k` above 1 and `t`
from the half-angle tangent of the cosine `s` on. Where the enclosure of `k - 1` does not tell it from zero, its lower
bound comes from the enclosure of its reciprocal, whose upper end is positive at any number of bits. -/
def least (k : Surd) (n : Nat) (s : Surd) : Rat :=
  let l := (Iv.ofSurd (k - 1) (3 * n)).lo
  let t := (tangent s (3 * n)).lo
  (if 0 < l then l else 1 / (Iv.ofSurd (1 / (k - 1)) (3 * n)).hi) + t * t

/-- `x.reaches n` holds when `n` halvings reach the narrowest peak of the integrand of `x` (`Integral.reaches`). Only a
weight `1 / (s + k)` has a narrow one, where `k` is near 1 and `s` comes near -1. Where `x.reaches n` does not hold,
`x.enclose n` holds the integral but is wide. -/
def reaches (x : Swing) (n : Nat) : Bool :=
  match x.weight with
  | .over k => x.lo.sign ≥ 0 || Integral.reaches n (least k n (-x.lo))
  | _ => true

/-- `x.part n back lo hi` is an enclosure of the integral between two cosines from 0 to 1, to about `n` bits where `n`
halvings reach its narrowest peak (`Integral.enclose`). We integrate in the tangent `t` of half the angle, with
`s = (1 - t²) / (1 + t²)`. With `back` the angles are measured from the other side, and `s` is a negative cosine. -/
def part (x : Swing) (n : Nat) (back : Bool) (lo hi : Surd) : Iv :=
  let of := fun (x : Surd) => Iv.ofSurd x (3 * n)
  let q := if back then -x.q else x.q
  let under := [x.p + q + x.r, 0, 2 * (x.r - x.p), 0, x.p - q + x.r].map of
  let whole := fun (l : List Rat) => l.map Iv.ofRat
  let go := fun (num den : List Iv) (low : Rat) => Integral.enclose n num den under low (tangent hi (3 * n)) (tangent lo (3 * n))
  match x.weight with
  | .one => go (whole [2]) (whole [1, 0, 2, 0, 1]) 1
  | .cos => go (whole (if back then [-2, 0, 2] else [2, 0, -2])) (whole [1, 0, 3, 0, 3, 0, 1]) 1
  | .square => go (whole [2, 0, -4, 0, 2]) (whole [1, 0, 4, 0, 6, 0, 4, 0, 1]) 1
  | .over k =>
    let a := if back then k - 1 else k + 1; let c := if back then k + 1 else k - 1
    go (whole [2]) ([a, 0, a + c, 0, c].map of) (if back then least k n hi else 1)

/-- `x.enclose n` is an enclosure of the integral, whatever `n` is, and to about `n` bits where `x.reaches n`. Up to
a right angle we compute it directly, and beyond one as if from the other side. -/
def enclose (x : Swing) (n : Nat) : Iv :=
  if x.hi.sign < 0 then x.part n true (-x.hi) (-x.lo) else
    if x.lo.sign < 0 then x.part n false 0 x.hi + x.part n true 0 (-x.lo) else x.part n false x.lo x.hi

def toString (x : Swing) : String :=
  let w := match x.weight with | .one => "" | .cos => "cos θ·" | .square => "cos²θ·" | .over k => s!"1/(cos θ + {k})·"
  s!"∫[cos θ: {x.lo}..{x.hi}] {w}√(({x.p})cos²θ + ({x.q})cos θ + {x.r})dθ"

end Swing
end LeanKernel
