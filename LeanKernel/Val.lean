import LeanKernel.Integral

/-!
# Exact measures

In this file we define `Val`, an exact measure. It is a sum of exact numbers times powers of `π`, arc cosines, inverse
hyperbolic cosines for logarithms, and, where there is no closed form, the integrals that they come to.

## Main definitions

* `LeanKernel.Mono`: a product of a power of `π`, arc cosines and integrals.
* `LeanKernel.Val`: an exact measure.
* `LeanKernel.Val.enclose`: an enclosure of a measure, which excludes zero where it can.
* `LeanKernel.Val.isZero`: an exact test for zero.
* `LeanKernel.Val.sign?`: the sign of a measure, where it is decided.

## Tags

exact arithmetic, closed form, arc cosine, logarithm, zero test
-/

namespace LeanKernel

/-- `π^pow` times the arc cosines of `arcs`. Where the number is greater than 1, its factor is the inverse hyperbolic
cosine `ln (x + √(x² - 1))` instead. -/
structure Mono where
  pow : Nat
  arcs : List Surd
  swings : List Swing := []
deriving BEq, DecidableEq, Repr, Inhabited

structure Val where
  terms : List (Mono × Surd)
deriving BEq, DecidableEq, Repr, Inhabited

namespace Val

def insert (m : Mono) (c : Surd) : List (Mono × Surd) → List (Mono × Surd)
  | [] => if c.isZero then [] else [(m, c)]
  | (n, d) :: rest =>
    if c.isZero then (n, d) :: rest
    else if m = n then (if (c + d).isZero then rest else (n, c + d) :: rest)
    else if m.arcs.length < n.arcs.length || m.arcs.length = n.arcs.length && m.pow < n.pow then
      (m, c) :: (n, d) :: rest
    else (n, d) :: insert m c rest

def ofSurd (c : Surd) : Val := ⟨insert ⟨0, [], []⟩ c []⟩
instance : Coe Surd Val := ⟨ofSurd⟩
instance (n : Nat) : OfNat Val n := ⟨ofSurd (Surd.ofRat n)⟩

def add (a b : Val) : Val := ⟨a.terms.foldr (fun t acc => insert t.1 t.2 acc) b.terms⟩
def neg (a : Val) : Val := ⟨a.terms.map fun t => (t.1, -t.2)⟩
def mul (a b : Val) : Val :=
  ⟨a.terms.foldr (fun t acc => b.terms.foldr (fun s acc =>
    insert ⟨t.1.pow + s.1.pow, t.1.arcs ++ s.1.arcs, t.1.swings ++ s.1.swings⟩ (t.2 * s.2) acc) acc) []⟩

instance : Add Val := ⟨add⟩
instance : Neg Val := ⟨neg⟩
instance : Sub Val := ⟨fun a b => a + -b⟩
instance : Mul Val := ⟨mul⟩

def pi : Val := ⟨[(⟨1, [], []⟩, 1)]⟩
def sum (l : List Val) : Val := l.foldr (· + ·) 0

/-- `acos x` is the arc cosine of `x`. Where the cosine is one of the known values, it is a fraction of `π`. -/
def acos (x : Surd) : Val :=
  let neg := Surd.sign x < 0
  let a := if neg then -x else x
  let part := fun (q : Rat) => ofSurd (Surd.ofRat q) * pi
  let v := if a.isZero then part (1 / 2)
    else if a = 1 then 0
    else if a = Surd.ofRat (1 / 2) then part (1 / 3)
    else if a = .flat ⟨[(2, 1 / 2)]⟩ then part (1 / 4)
    else if a = .flat ⟨[(3, 1 / 2)]⟩ then part (1 / 6)
    else ⟨[(⟨0, [a], []⟩, 1)]⟩
  if neg then pi - v else v

/-- `acosh x` is the inverse hyperbolic cosine of a number `x` from 1 up. The logarithm `ln y` is the inverse
hyperbolic cosine of `(y + 1 / y) / 2`. -/
def acosh (x : Surd) : Val := if x = 1 then 0 else ⟨[(⟨0, [x], []⟩, 1)]⟩

/-- `log x` is the logarithm of a positive number `x`. -/
def log (x : Surd) : Val :=
  let v := acosh ((x + x.inv) / 2)
  if Surd.lt x 1 then -v else v

/-- `wide x` holds when the element `x` of `arcs` stands for an inverse hyperbolic cosine. -/
def wide (x : Surd) : Bool := Surd.lt 1 x

def encloseTo (n : Nat) (a : Val) : Iv :=
  let turn : Iv := if n = Iv.bits then Iv.pi else Iv.piTo n
  a.terms.foldl (fun acc (m, c) =>
    let p := (List.range m.pow).foldl (fun (acc : Iv) _ => acc.mul turn n) (Iv.ofSurd c n)
    let p := m.swings.foldl (fun (acc : Iv) x => acc.mul (x.enclose n) n) p
    acc + m.arcs.foldl (fun (acc : Iv) x => acc.mul (if wide x then Iv.acosh (Iv.ofSurd x n) n else Iv.acos (Iv.ofSurd x n) n) n) p) (Iv.ofRat 0)

/-- `a.enclose` is an enclosure of `a`, which excludes zero where it can. A value that is almost zero, such as that of a
face that has shrunk almost to a point, is distinguished from zero only with more bits. If the enclosure still contains
zero, it does not decide the sign of `a`: `sign?` tells a zero apart from that. -/
def enclose (a : Val) : Iv :=
  let x := a.encloseTo Iv.bits
  if a.terms.isEmpty || !x.hasZero then x else
    (([3, 9] : List Nat).findSome? fun k =>
      let y := a.encloseTo (k * Iv.bits)
      if y.hasZero then none else some y).getD x

/-- `a.decimal? n` is `a` as a decimal with `n` places, within one unit in the last. Where the current bits don't
determine the places, we use more bits, since a decimal place is less than four bits. It is `none` where eight times as
many still don't determine them. -/
def decimal? (a : Val) (n : Nat) : Option String :=
  (a.enclose.decimal? n).orElse fun _ =>
    ([1, 2, 4, 8] : List Nat).findSome? fun k => (a.encloseTo (k * max Iv.bits (4 * n))).decimal? n

/-- `times wide a b` composes the rotations `(cos a, sin a)` and `(cos b, sin b)` into `(cos (a + b), sin (a + b))`.
With `wide`, it does the same for `(cosh a, sinh a)` and `(cosh b, sinh b)`. -/
def times (wide : Bool) (a b : Surd × Surd) : Surd × Surd :=
  ((if wide then a.1 * b.1 + a.2 * b.2 else a.1 * b.1 - a.2 * b.2), a.1 * b.2 + a.2 * b.1)

/-- `power wide z n` is the rotation `z` composed with itself `n` times, by repeated squaring. -/
def power (wide : Bool) (z : Surd × Surd) (n : Nat) : Surd × Surd :=
  if n = 0 then (1, 0) else
  let h := power wide (times wide z z) (n / 2)
  if n % 2 = 1 then times wide z h else h
termination_by n
decreasing_by omega

/-- `arcIv wide x n` encloses the arc cosine of `x`, or the inverse hyperbolic cosine with `wide`. With no `x` it
encloses `π`. -/
def arcIv (wide : Bool) (x : Option Surd) (n : Nat := Iv.bits) : Iv :=
  match x with
  | none => Iv.piTo n
  | some x => if wide then Iv.acosh (Iv.ofSurd x n) n else Iv.acos (Iv.ofSurd x n) n

/-- `turnStep wide z p` composes the rotation `z` with the rotation of the arc `p.1` taken `p.2` times. It is `none`
when the sine of that arc is not a sum of roots. -/
def turnStep (wide : Bool) (z : Surd × Surd) (p : Option Surd × Int) : Option (Surd × Surd) := do
  let one ← match p.1 with
    | none => some ((-1, 0) : Surd × Surd)
    | some x => (if wide then x * x - 1 else 1 - x * x).root?.map (x, ·)
  let one := if p.2 < 0 then (one.1, -one.2) else one
  return times wide z (power wide one p.2.natAbs)

/-- `arcSum wide l` encloses the sum of the integer multiples `l` of arcs. -/
def arcSum (wide : Bool) (l : List (Option Surd × Int)) : Iv :=
  l.foldl (fun acc p => acc + Iv.ofRat p.2 * arcIv wide p.1) (Iv.ofRat 0)

/-- `noTurn wide l` holds when `Σ n·acos(x) + k·π` is zero, with `n` and `k` integers, and `π` where there is no
cosine. The unit complex numbers `x + i√(1 - x²)`, each raised to its `n`, multiply to `(-1)^k` exactly when the sum is
a whole number of full turns. The sum is zero turns, and no other number of turns, when it lies within less than one
turn of zero. The same holds for inverse hyperbolic cosines (`wide`), using `x + j√(x² - 1)` with `j² = 1`, whose
product is 1 only at zero. -/
def noTurn (wide : Bool) (l : List (Option Surd × Int)) : Bool :=
  let at_ := arcSum wide l
  l.foldlM (turnStep wide) (1, 0) == some (1, 0) && (wide || at_.hasZero && at_.hi - at_.lo < 2 * Iv.pi.lo)

/-- `dotQ a b` is the dot product of the rational rows `a` and `b`. -/
def dotQ (a b : List Rat) : Rat := (List.zipWith (· * ·) a b).foldl (· + ·) 0

/-- `orthogonal b` is the Gram–Schmidt orthogonalization of the rows `b`: each row minus its projections onto the rows
before it, together with the projection coefficients. -/
def orthogonal (b : List (List Rat)) : List (List Rat) × List (List Rat) :=
  b.foldl (fun (star, mu) bi =>
    let m := star.map fun s => dotQ bi s / dotQ s s
    (star ++ [(star.zip m).foldl (fun acc (s, f) => List.zipWith (fun x y => x - f * y) acc s) bi], mu ++ [m])) ([], [])

/-- `lll fuel k b` is the Lenstra–Lenstra–Lovász reduction, with `δ = 3/4`, of a basis `b` of independent integer
rows, from row `k` on. Each row is reduced by the integer multiples of the rows before it that bring it closest to
their span, and two adjacent rows are swapped when the later one is much shorter. A swap brings the product of the Gram
determinants, an integer of at least one, below three quarters of itself, so the `fuel` that `reduced` supplies is
never used up. -/
def lll (fuel k : Nat) (b : Array (List Int)) : Array (List Int) :=
  match fuel with
  | 0 => b
  | fuel + 1 =>
    if b.size ≤ k then b else
    let q := fun (x : List Int) => x.map fun (y : Int) => (y : Rat)
    let star := (orthogonal ((b.extract 0 k).toList.map q)).1
    let bk := (List.range k).reverse.foldl (fun (bk : List Int) j =>
      let f := (dotQ (q bk) star[j]! / dotQ star[j]! star[j]! + 1 / 2).floor
      List.zipWith (fun x y => x - f * y) bk b[j]!) b[k]!
    let b := b.set! k bk
    if k = 0 then lll fuel 1 b else
    let (star, mu) := orthogonal ((b.extract 0 (k + 1)).toList.map q)
    let m := mu[k]![k - 1]!
    if dotQ star[k]! star[k]! ≥ (3 / 4 - m * m) * dotQ star[k - 1]! star[k - 1]! then lll fuel (k + 1) b
    else lll fuel (max (k - 1) 1) (b.swapIfInBounds (k - 1) k)

/-- `reduced b` runs `lll` to completion. With `n` rows of squared length at most `B`, the product of the Gram
determinants is at most `B^(n(n+1)/2)`, so there are fewer than `3 n (n+1)/2 (log₂ B + 1)` swaps. The fuel covers those,
as many forward steps again, and `n` more. -/
def reduced (b : List (List Int)) : List (List Int) :=
  let n := b.length
  let big := b.foldl (fun m x => max m (x.foldl (fun s (y : Int) => s + y.natAbs * y.natAbs) 0)) 1
  (lll (n + 3 * n * (n + 1) * (Nat.log2 big + 1)) 0 b.toArray).toList

/-- `relations at_` is a list of candidate integer relations `n` with `Σ nᵢ vᵢ = 0` among the numbers enclosed by `at_`.
They are the rows of a reduced basis of the rows `(eᵢ, ⌊s vᵢ⌉)`, with `s` as large as the precision of the enclosures
at `Iv.bits`, along which the sum is enclosed around zero at twice that precision. The other rows of the basis have
length of the order of a power of `s`, and their sums are of the order of the same power of `1/s`: about as small as
the enclosures used to build the rows, but not as small as those at twice the precision. The relations are only found
here, not proved: the caller proves each before relying on it. -/
def relations (at_ : Nat → List Iv) : List (List Int) :=
  let v := at_ Iv.bits
  let wide := v.foldl (fun m x => max m (x.hi - x.lo)) 0
  let s : Rat := if wide > 0 then ((1 / wide).floor : Int) else (2 ^ Iv.bits : Nat)
  let n := v.length
  let rows := v.zipIdx.map fun (x, i) =>
    (List.range n).map (fun j => if i = j then (1 : Int) else 0) ++ [((x.lo + x.hi) / 2 * s + 1 / 2).floor]
  let fine := at_ (2 * Iv.bits)
  (reduced rows).map (·.take n) |>.filter fun k => k.any (· ≠ 0) &&
    ((List.zipWith (fun (x : Iv) (k : Int) => Iv.ofRat k * x) fine k).foldl (· + ·) (Iv.ofRat 0)).hasZero

/-- `clearBy basis x` is the row `x` minus the multiples of the rows of `basis` that clear it at each row's pivot,
its first nonzero entry. -/
def clearBy (basis : List (Nat × List Rat)) (x : List Rat) : List Rat :=
  basis.foldl (fun x pr => let f := x.getD pr.1 0 / pr.2.getD pr.1 1; List.zipWith (fun a b => a - f * b) x pr.2) x

/-- `addRow basis r` adds `r`, cleared by `basis`, to `basis` when anything of it remains. -/
def addRow (basis : List (Nat × List Rat)) (r : List Rat) : List (Nat × List Rat) :=
  let r := clearBy basis r
  match r.findIdx? (· ≠ 0) with
  | some p => basis ++ [(p, r)]
  | none => basis

/-- `inSpan rows c` holds when `c` is a rational linear combination of `rows`, by Gaussian elimination. -/
def inSpan (rows : List (List Rat)) (c : List Rat) : Bool :=
  rows.all (·.length = c.length) && (clearBy (rows.foldl addRow []) c).all (· = 0)

/-- `related wide l` is `noTurn` for rational coefficients. The sum is zero when its coefficients are a rational
combination of integer relations among its arcs and `π`, each proved by `noTurn`. Scaled to integers, the coefficients
themselves may be far too large to raise a rotation to, since they are as long as the numbers they are built from, as
for `tan 2°`, while the relations are short, as `acos x + acos y = π/2`. `relations` finds which relations there are,
and `noTurn` proves that they hold. -/
def related (wide : Bool) (l : List (Option Surd × Rat)) : Bool :=
  let xs := l.map (·.1)
  let c := l.map (·.2)
  c.all (· = 0) ||
  let proved := (relations fun b => xs.map (arcIv wide · b)).filter fun n => noTurn wide (xs.zip n)
  inSpan (proved.map (·.map fun (k : Int) => (k : Rat))) c

/-- `once l` keeps the first occurrence of each element of `l`, compared syntactically. The same number written two
ways counts twice, so that no part kept for it is dropped. -/
def once {α : Type} [DecidableEq α] (l : List α) : List α := l.foldr (fun x acc => if x ∈ acc then acc else x :: acc) []

/-- `coeff c m` is the coefficient of the root monomial `m` in the exact number `c`. -/
def coeff (c : Surd) (m : Nat × List Surd) : Rat := ((c.parts.filter (·.1 = m)).map (·.2)).sum

/-- `a.isZero` holds when `a` is zero. This is decided exactly, so it never holds for a value that is only close to
zero. Arc cosines are combined with `π`, as in `acos(1/3) + acos(-1/3) - π`. Where that would need a root that is not a
sum of roots or of their products, `isZero` is false. -/
def isZero (a : Val) : Bool :=
  -- The terms multiplying one integral and those multiplying another must each sum to zero on their own. We do not
  -- consider that two of them, or a few, may be related.
  (once (a.terms.map (·.1.swings))).all fun own =>
  let ts := a.terms.filter (·.1.swings = own)
  -- A power of `π` is grouped with the arc cosines of one power less. A plain number is grouped with neither.
  ts.all (·.1.arcs.length ≤ 1) &&
  (once (ts.map fun t => t.1.pow + t.1.arcs.length)).all fun p =>
    let ts := ts.filter fun t => t.1.pow + t.1.arcs.length = p
    if ts.all (·.1.arcs.isEmpty) then (ts.foldl (fun (s : Surd) t => s + t.2) 0).isZero else
    -- The terms multiplying one root, and those multiplying another, each sum to zero on their own, and so do arc
    -- cosines and logarithms.
    (once (ts.flatMap fun t => t.2.parts.map (·.1))).all fun m =>
      let l := (ts.map fun t => (t.1.arcs.head?, coeff t.2 m)).filter (·.2 ≠ 0)
      related true (l.filter (·.1.any wide)) && related false (l.filter (!·.1.any wide))

def toString (a : Val) : String :=
  match a.terms with
  | [] => "0"
  | ts => (ts.zipIdx.map fun ((m, c), i) =>
      let one := c.parts.length ≤ 1
      let minus := one && Surd.sign c < 0
      let c := if minus then -c else c
      let sgn := if minus then (if i = 0 then "-" else " - ") else (if i = 0 then "" else " + ")
      let names := (if m.pow = 0 then [] else [if m.pow = 1 then "π" else s!"π^{m.pow}"]) ++
        (m.arcs.map fun x => if wide x then s!"acosh({x})" else s!"acos({x})") ++ m.swings.map Swing.toString
      let coef := if one then s!"{c}" else s!"({c})"
      let all := if c = 1 && !names.isEmpty then names else if names.isEmpty then [s!"{c}"] else coef :: names
      sgn ++ String.intercalate "·" all).foldl (· ++ ·) ""

instance : ToString Val := ⟨toString⟩

/-- `a.sign?` is the sign of `a`, as `-1`, `0` or `1`, where it is decided: by an enclosure that excludes zero, by
`Surd.sign`, which decides exactly the sign of a number times a power of `π` (one term with no arc cosines or
integrals), or by `isZero`, which decides zero exactly. It is `none` where none of these decides it, as for a sum of
such terms, or of arc cosines, that is too near zero for the bits `enclose` uses, or one that is zero in a way
`isZero` does not see. -/
def sign? (a : Val) : Option Int :=
  match a.enclose.signOf with
  | some s => some s
  | none =>
    match a.terms with
    | [(⟨_, [], []⟩, c)] => some c.sign
    | _ => if a.isZero then some 0 else none

end Val
end LeanKernel
