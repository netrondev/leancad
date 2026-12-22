import LeanKernel.Alg

/-!
# Intersection curves of a cylinder and a quadric

In this file we represent exactly the intersection curve of a circular cylinder and a quadric, or of a cone and a
sphere. Along a ruling of the cylinder at angle `θ`, the quadric is `A z² + B z + C`, so the curve lies at `z = m ± √D`,
with `m` and `D` built from the cosine and sine of the angle. Where the curve meets a further surface is determined
exactly, by the roots of a polynomial in the tangent of half the angle.

## Main definitions

* `LeanKernel.Along`: an intersection curve parametrized by its angle about the axis.
* `LeanKernel.Surf.crossed`: the intersection curve of a cylinder and a quadric, or of a cone and a sphere.
* `LeanKernel.Along.meets`: the points where an intersection curve meets a surface, exactly.
* `LeanKernel.Along.at`, `LeanKernel.Along.way`: the point and the tangent of a curve at an angle, on either root.
* `LeanKernel.Along.backs`: the angles where the two roots of a curve coincide.
* `LeanKernel.Along.next`: the first corner reached from an angle along a root.
* `LeanKernel.Along.box`: a box containing a curve.

## Tags

intersection curve, cylinder, cone, sphere, quadric, half-angle tangent, exact roots
-/

namespace LeanKernel

abbrev Res := Except String

/-- `rootOf what x` is the root of `x`, which is needed exactly, or an error about `what` that gives the reason there is
none. -/
def rootOf (what : String) (x : Surd) : Res Surd :=
  match x.root? with
  | some r => .ok r
  | none => .error s!"{what}: the root of {x}, which is below zero or of numbers too long"

/-- An angle, given by its cosine and sine. -/
abbrev Turn := Surd × Surd

/-- A curve on a cylinder parametrized by its angle `θ` about the axis, measured from `e` toward `f`, both as long as
the radius. It lies at axial distance `m ± √(p cos² θ + q cos θ + r)` from the cylinder's point, where `m` has the
coefficients `mean` of 1, the cosine, the sine, their squares and their product. On a cone, `e` and `f` are unit
vectors, and the point is that multiple of `cos θ e + sin θ f + h k` from its apex, with `flare` giving `h`. -/
structure Along where
  c : P3
  k : P3
  e : P3
  f : P3
  mean : Surd × Surd × Surd × Surd × Surd × Surd
  root : Option (Surd × Surd × Surd)
  flare : Option Surd
deriving BEq, DecidableEq, Repr, Inhabited

/-- A polynomial in `w`, the offset of a point of an intersection curve from its mean, with coefficients in `Turned`. A
surface's polynomial along an intersection curve takes this form. -/
structure Wed where
  c : List Turned

namespace Wed
def zero : Turned := ⟨⟨[]⟩, 0⟩
def zip (f : Turned → Turned → Turned) : List Turned → List Turned → List Turned
  | [], b => b.map (f zero)
  | x :: a, b => f x (b.headD zero) :: zip f a b.tail
instance : Arith Wed where
  add a b := ⟨zip (· + ·) a.c b.c⟩
  sub a b := ⟨zip (· - ·) a.c b.c⟩
  mul a b := ⟨a.c.foldr (fun x acc => zip (· + ·) (b.c.map (x * ·)) (zero :: acc)) []⟩
  of x := ⟨[Arith.of x]⟩
/-- `a.split d` is the pair `(A, B)` with `a = A + B w`, where `w² = d`. -/
def split (a : Wed) (d : Turned) : Turned × Turned := a.c.foldr (fun x (A, B) => (x + d * B, A)) (zero, zero)
end Wed

/-- `a.onTurn far` is the point of the curve at the angle `(X, Y)` and at offset `w` from its mean, together with the
radicand there. The angle is given by `t`, the tangent of half the angle from `e`, or from `-e` when `far` holds. -/
def Along.onTurn (a : Along) (far : Bool) : V3 Wed × Turned :=
  let k : Surd := if far then -1 else 1
  let X : Turned := ⟨Poly.trim [k, 0, -k], 1⟩
  let Y : Turned := ⟨Poly.trim [0, 2 * k], 1⟩
  let of : Surd → Turned := Arith.of
  let (n, mx, my, xx, yy, xy) := a.mean
  let M := of n + of mx * X + of my * Y + of xx * X * X + of yy * Y * Y + of xy * X * Y
  let D := match a.root with
    | some (p, q, r) => of p * X * X + of q * X + of r
    | none => Wed.zero
  let side := fun (c e f k : Surd) => match a.flare with
    | none => (⟨[of c + of e * X + of f * Y + of k * M, of k]⟩ : Wed)
    | some h => let L := of e * X + of f * Y + of (h * k); ⟨[of c + M * L, L]⟩
  (⟨side a.c.x a.e.x a.f.x a.k.x, side a.c.y a.e.y a.f.y a.k.y, side a.c.z a.e.z a.f.z a.k.z⟩, D)

/-- `a.meets s` lists the points where the curve `a` meets the surface `s`, each once and exactly, as the tangent of
half its angle, from `-1` to `1`. The flag is `false` for the tangent from `e`, and `true` for the half of the curve
farther from `e`, with the tangent from `-e`. With each point comes the root it lies on: the higher (`some true`), the
lower (`some false`), or `none` where the two coincide. Where the curve has one root, it is the higher. Each point is
isolated between two numbers, and between them the curve is present on that root. The result is `none` if the curve lies
in the surface. -/
def Along.meets (a : Along) (s : Surf) : Res (Option (List (Bool × Alg × Option Bool))) := do
  let chart := fun (far : Bool) => (do
    let (p, D) := a.onTurn far
    let (A, B) := (s.poly (α := Wed) p).split D
    let one := a.root.isNone
    if A.num.isZero && (one || B.num.isZero) then return none
    let R := if one then A else A * A - B * B * D
    if R.num.isZero then throw "a crossing one root of which lies in a surface"
    -- Each root of `R` is isolated as a root of `R D`, so its interval holds no root of `D` other than possibly the
    -- root itself, and the curve is present at any number there.
    let some (l : List Alg) := (if one then R else R * D).num.roots | throw "the roots of a polynomial were not told apart"
    let l := l.filter fun (x : Alg) => if far then x.cmpRat (-1) > 0 && x.cmpRat 1 < 0 else x.cmpRat (-1) ≥ 0 && x.cmpRat 1 ≤ 0
    if one then return some (l.map fun x => (far, x, some true))
    -- (Each sign at all the roots at once, so that its chain is made once: `Alg.signs`.)
    let l := (l.zip (Alg.signs R.num l)).filterMap fun (x, r) => if r == 0 then some x else none
    let d := Thunk.mk fun _ => Alg.signs D.num l
    let ab := Thunk.mk fun _ => Alg.signs (A * B).num l
    return some ((l.zip (Alg.signs B.num l)).zipIdx.flatMap fun ((x, b), i) =>
      if b == 0 then
        let d := d.get.getD i 0
        if d < 0 then [] else if d == 0 then [(far, x, none)] else [(far, x, some true), (far, x, some false)]
      else
        let ab := ab.get.getD i 0
        if ab == 0 then [(far, x, none)] else [(far, x, some (ab < 0))]) : Res (Option (List (Bool × Alg × Option Bool))))
  let (some near, some far) := (← chart false, ← chart true) | return none
  return some (near ++ far)

/-- The angle of the point `p`, as its cosine and sine, together with how far along it is. -/
def Along.place (a : Along) (p : P3) : (Surd × Surd) × Surd :=
  let d := p - a.c
  let z := d.dot a.k
  match a.flare with
  | none => let r2 := a.e.dot a.e; ((d.dot a.e / r2, d.dot a.f / r2), z)
  | some h => ((d.dot a.e * h / z, d.dot a.f * h / z), z / h)

/-- `cylFrame a r2` is a frame about the axis `a` of a circular cylinder of radius `√r2`: the unit vector `k` along the
axis, and vectors `u` and `v` perpendicular to it and to each other, each as long as the radius. -/
def cylFrame (a : P3) (r2 : Surd) : Res (P3 × P3 × P3) := do
  let of := rootOf "a crossing's frame"
  let k := a.smul (← of (a.dot a)).inv
  let u := if k.x.isZero && k.y.isZero then (vec 1 0 0 : P3) else vec (-k.y) k.x 0
  let u := u.smul (← of (r2 / u.dot u))
  return (k, u, k.cross u)

/-- `t.tenAt c u v k` is the coefficients `n`, `x`, `y`, `z`, `xx`, `yy`, `zz`, `xy`, `xz`, `yz` of the polynomial of
`t` in the frame `c`, `u`, `v`, `k`, taken as a quadric and found from its values at ten points. -/
def Surf.tenAt (t : Surf) (c u v k : P3) : Surd × Surd × Surd × Surd × Surd × Surd × Surd × Surd × Surd × Surd :=
  let at_ := fun (x y z : Surd) => t.poly (c + u.smul x + v.smul y + k.smul z)
  let n := at_ 0 0 0
  let pair := fun (p q : Surd) => ((p - q) / 2, (p + q) / 2 - n)
  let (x, xx) := pair (at_ 1 0 0) (at_ (-1) 0 0)
  let (y, yy) := pair (at_ 0 1 0) (at_ 0 (-1) 0)
  let (z, zz) := pair (at_ 0 0 1) (at_ 0 0 (-1))
  (n, x, y, z, xx, yy, zz, at_ 1 1 0 - n - x - xx - y - yy, at_ 1 0 1 - n - x - xx - z - zz, at_ 0 1 1 - n - y - yy - z - zz)

/-- `alikeWay dx dy dxx dyy dxy` is the unit vector about which `dx cos + dy sin + dxx cos² + dxy cos sin + dyy sin²`
can be symmetric. It is the direction of `(dx, dy)`, reversed so that the term in the cosine decreases, or, where `(dx,
dy)` is zero, an axis of the quadratic part. -/
def alikeWay (dx dy dxx dyy dxy : Surd) : Res (Surd × Surd) := do
  let of := rootOf "a crossing's frame"
  let (p, q) : Surd × Surd ←
    if !(dx.isZero && dy.isZero) then pure (-dx, -dy)
    else if dxy.isZero then pure (1, 0)
    else do let h := dxx - dyy; pure (h + (← of (h * h + dxy * dxy)), dxy)
  let len ← of (p * p + q * q)
  return (p / len, q / len)

/-- `crossedIn c k u v q` is the intersection curve of the circular cylinder with the frame `c`, `k`, `u`, `v` and the
quadric with the coefficients `q` in that frame, as `Surf.tenAt` gives them. -/
def crossedIn (c k u v : P3) (q : Surd × Surd × Surd × Surd × Surd × Surd × Surd × Surd × Surd × Surd) : Res Along := do
  let (n, x, y, z, xx, yy, zz, xy, xz, yz) := q
  if zz.isZero then
    if !(xz.isZero && yz.isZero) || z.isZero then throw "a crossing that runs along a cylinder without end"
    let m := fun (a : Surd) => -a / z
    return ⟨c, k, u, v, (m n, m x, m y, m xx, m yy, m xy), none, none⟩
  -- This is the radicand in terms of the cosine and the sine. The direction `e` is the one it is symmetric about,
  -- oriented so that the term in the cosine decreases.
  let w := 4 * zz * zz
  let dx := (2 * z * xz - 4 * zz * x) / w; let dy := (2 * z * yz - 4 * zz * y) / w
  let dxx := (xz * xz - 4 * zz * xx) / w; let dyy := (yz * yz - 4 * zz * yy) / w
  let dxy := (2 * xz * yz - 4 * zz * xy) / w
  let (p, q) ← alikeWay dx dy dxx dyy dxy
  if !(q * dx - p * dy).isZero || !(2 * p * q * (dyy - dxx) + (p * p - q * q) * dxy).isZero then
    throw "a crossing that is not alike on two sides is not measured"
  let along := dxx * p * p + dxy * p * q + dyy * q * q
  let aside := dxx * q * q - dxy * p * q + dyy * p * p
  let m := fun (a : Surd) => -a / (2 * zz)
  return ⟨c, k, u.smul p + v.smul q, v.smul p - u.smul q, (m z, m (xz * p + yz * q), m (yz * p - xz * q), 0, 0, 0),
    some (along - aside, dx * p + dy * q, (z * z - 4 * zz * n) / w + aside), none⟩

/-- `crossedCone c a k2 o r2` is the intersection curve of the cone from the apex `c` out along `a`, where `k2` is the
squared tangent of its half angle, and the sphere with centre `o` and squared radius `r2`. -/
def crossedCone (c a : P3) (k2 : Surd) (o : P3) (r2 : Surd) : Res Along := do
  -- Along a ruling of the cone, a sphere is quadratic in the distance out. The quadratic is
  -- `(1 + h²) ρ² - 2 (d cos θ + h z) ρ + |o - c|² - r²`.
  let of := rootOf "a crossing's frame"
  let k := a.smul (← of (a.dot a)).inv
  let w := o - c
  let z := w.dot k
  let aside := w - k.smul z
  let d ← of (aside.dot aside)
  if d.isZero then throw "a ball in a cone's middle crosses it in circles"
  let e := aside.smul d.inv
  let h := (← of k2).inv
  let s := 1 + h * h
  let (m, n) := (h * z / s, d / s)
  return ⟨c, k, e, k.cross e, (m, n, 0, 0, 0, 0), some (n * n, 2 * m * n, m * m - (w.dot w - r2) / s), some h⟩

/-- The intersection curve of a cylinder and a quadric, or of a cone and a sphere. -/
def Surf.crossed (s t : Surf) : Res Along := do
  if let (.cone c a k2, .sphere o r2) := (s, t) then return ← crossedCone c a k2 o r2
  let .cyl c a r2 := s | throw "a crossing with no round cylinder in it is not measured"
  -- The surface is read from its polynomial at ten points, which determine no more than a quadric.
  unless t.second do throw s!"a cylinder's crossing with {t.told}, not of the second degree, is not measured"
  let (k, u, v) ← cylFrame a r2
  crossedIn c k u v (t.tenAt c u v k)

/-- `a.level x y` is the mean `m` of the curve at the angle `(x, y)`, together with its derivative with respect to the
angle. -/
def Along.level (a : Along) (x y : Surd) : Surd × Surd :=
  let (n, mx, my, xx, yy, xy) := a.mean
  (n + mx * x + my * y + xx * x * x + yy * y * y + xy * x * y,
    my * x - mx * y + 2 * (yy - xx) * x * y + xy * (x * x - y * y))

/-- `a.under x y` is the radicand of the curve at the angle `(x, y)`, together with its derivative with respect to the
angle. Both are zero where the curve has no root. -/
def Along.under (a : Along) (x y : Surd) : Surd × Surd :=
  match a.root with
  | some (p, q, r) => (p * x * x + q * x + r, -(2 * p * x + q) * y)
  | none => (0, 0)

/-- `a.at x y high` is the point of the curve at the angle `(x, y)`, on the higher root, or on the lower one when `high`
is false. It is `none` where the curve has no point there. -/
def Along.at (a : Along) (x y : Surd) (high : Bool) : Option P3 := do
  let w ← if a.root.isNone then some 0 else (a.under x y).1.root?
  let z := (a.level x y).1 + (if high then w else -w)
  match a.flare with
  | none => some (a.c + a.e.smul x + a.f.smul y + a.k.smul z)
  | some h => some (a.c + (a.e.smul x + a.f.smul y + a.k.smul h).smul z)

/-- `a.way x y high` is the tangent of the curve at the angle `(x, y)` on the higher or the lower root, scaled by twice
the root. It points counter-clockwise along the higher root and back along the lower one, which is a single direction
along the curve where the two roots coincide, the curve turning back there. -/
def Along.way (a : Along) (x y : Surd) (high : Bool) : Option P3 := do
  let (m, m') := a.level x y
  let (d, d') := a.under x y
  let w ← if a.root.isNone then some 0 else d.root?
  let (two, w, d') := if a.root.isNone then ((1 : Surd), (0 : Surd), (0 : Surd)) else (2 * w, (if high then w else -w), if high then d' else -d')
  let turn := a.e.smul (-y) + a.f.smul x
  let v := match a.flare with
    | none => turn.smul two + a.k.smul (two * m' + d')
    | some h => (a.e.smul x + a.f.smul y + a.k.smul h).smul (two * m' + d') + turn.smul (two * (m + w))
  some (if high || a.root.isNone then v else -v)

/-- `turnOf far t` is the angle at which the tangent of half the angle from `e` is `t`, or, when `far` holds, the
tangent of half the angle from `-e`. -/
def turnOf (far : Bool) (t : Rat) : Turn :=
  let d := 1 + t * t
  let k : Rat := if far then -1 else 1
  (Surd.ofRat (k * (1 - t * t) / d), Surd.ofRat (k * (2 * t) / d))

/-- `a.wayOn x y high side` is the tangent of the curve at the angle `(x, y)` on a root, as in `Along.way`. Where the
roots cross there, it is the tangent on one side of the crossing, the counter-clockwise side when `side` is `some true`,
or the other side. There the root changes linearly in the angle, since the radicand grows as the square of the angle
from the crossing. -/
def Along.wayOn (a : Along) (x y : Surd) (high : Bool) (side : Option Bool) : Option P3 := do
  let (d, d') := a.under x y
  let some sd := side | a.way x y high
  let some (p, q, _) := a.root | a.way x y high
  if !(d.isZero && d'.isZero) then return ← a.way x y high
  -- Here `√D` behaves as `g |θ - θ₀|`, where `2 g²` is the derivative of `D'`.
  let g ← ((2 * p * y * y - (2 * p * x + q) * x) / 2).root?
  let (m, m') := a.level x y
  let w' := if sd == high then g else -g
  let turn := a.e.smul (-y) + a.f.smul x
  let v := match a.flare with
    | none => turn + a.k.smul (m' + w')
    | some h => (a.e.smul x + a.f.smul y + a.k.smul h).smul (m' + w') + turn.smul m
  return if high then v else -v

/-- `a.box` is a box that contains the whole curve. -/
def Along.box (a : Along) : Box :=
  let one : Iv := ⟨-1, 1⟩
  let of : Surd → Iv := Iv.ofSurd
  let (n, mx, my, xx, yy, xy) := a.mean
  let m := of n + of mx * one + of my * one + of xx * one * one + of yy * one * one + of xy * one * one
  let reach : Rat := match a.root with
    | some (p, q, r) => let d := of p * one * one + of q * one + of r; if d.hi ≤ 0 then 0 else Iv.sqrtHi d.hi
    | none => 0
  let z : Iv := ⟨m.lo - reach, m.hi + reach⟩
  let v : V3 Iv := V3.of a.c + match a.flare with
    | none => (V3.of a.e).smul one + (V3.of a.f).smul one + (V3.of a.k).smul z
    | some h => ((V3.of a.e).smul one + (V3.of a.f).smul one + (V3.of a.k).smul (of h)).smul z
  ⟨(v.x.lo, v.y.lo, v.z.lo), (v.x.hi, v.y.hi, v.z.hi)⟩

/-- `backsAt p q c twice` gives the angles with cosine `c`, where the radicand `p c² + q c + r` of an intersection curve
has a simple root in the cosine, or a double root when `twice` holds. Each is flagged `false` where the curve turns back
from one root to the other, and `true` where the two roots cross. At a cosine of `1` or `-1`, a simple root in the
cosine is a double root in the angle: it gives one angle where the curve continues on both sides, and none where it
continues on neither, the curve being that point alone. -/
def backsAt (p q c : Surd) (twice : Bool) : Option (List (Turn × Bool)) := do
  if (c - 1).sign > 0 || (c + 1).sign < 0 then return []
  let s ← (1 - c * c).root?
  if !s.isZero then
    return if twice then (if p.sign > 0 then [((c, s), true), ((c, -s), true)] else []) else [((c, s), false), ((c, -s), false)]
  -- Near this angle the cosine is below `1`, or above `-1`.
  let rising := if twice then p.sign > 0 else (2 * p * c + q).sign * c.sign < 0
  return if rising then [((c, (0 : Surd)), true)] else []

/-- `a.backs` lists the angles where the two roots of the curve coincide, as `backsAt` gives them. Since the radicand
depends on the cosine alone, these are the zeros of a quadratic in the cosine. It is `none` where the numbers are too
large for an exact root. -/
def Along.backs (a : Along) : Option (List (Turn × Bool)) := do
  let some (p, q, r) := a.root | some []
  if p.isZero then
    if q.isZero then return []
    return ← backsAt p q (-r / q) false
  let disc := q * q - 4 * p * r
  if disc.sign < 0 then return []
  if disc.isZero then return ← backsAt p q (-q / (2 * p)) true
  let root ← disc.root?
  return (← backsAt p q ((-q + root) / (2 * p)) false) ++ (← backsAt p q ((-q - root) / (2 * p)) false)

/-- `turnFrom a b` is the turn from the angle `a` to the angle `b`. -/
def turnFrom {α : Type} [Add α] [Sub α] [Mul α] (a b : α × α) : α × α :=
  (a.1 * b.1 + a.2 * b.2, a.1 * b.2 - a.2 * b.1)

/-- `a.ahead ccw x` is a key that orders the angles `x` by how far on from `a` they are, counter-clockwise when `ccw`
holds and clockwise otherwise. Angles up to a half revolution on come first, by decreasing cosine of the angle from `a`
to `x`, and the rest after them, by increasing cosine. It is `none` for `a` itself. -/
def Turn.ahead (a : Turn) (ccw : Bool) (x : Turn) : Option (Bool × Surd) :=
  let (c, s) := if ccw then turnFrom a x else turnFrom x a
  if s.isZero && c.sign > 0 then none
  else if s.sign > 0 || s.isZero then some (true, -c) else some (false, c)

def Turn.before (k l : Bool × Surd) : Bool := if k.1 != l.1 then k.1 else Surd.lt k.2 l.2

/-- `firstBy key l` is the element of `l` that comes first by its key under `Turn.before`, together with that key.
Elements with no key are skipped, and of two with equal keys the earlier one is kept. -/
def firstBy {β : Type} (key : β → Option (Bool × Surd)) (l : List β) : Option (β × (Bool × Surd)) :=
  l.foldl (fun b t => match key t, b with
    | none, _ => b
    | some k, none => some (t, k)
    | some k, some (_, k') => if Turn.before k k' then some (t, k) else b) none

/-- `Along.next corners pos high` is the first of the `corners` reached from the angle `pos` along the higher or the
lower root, in the direction the curve goes there. Each corner is an angle with the root it lies on, `none` meaning
both. A corner at `pos` itself comes last, after a full revolution. -/
def Along.next (corners : List (Turn × Option Bool)) (pos : Turn) (high : Bool) : Option (Turn × Option Bool) :=
  let at_ := fun (x : Turn) => (x.1 - pos.1).isZero && (x.2 - pos.2).isZero
  let key := fun (x : Turn) => if at_ x then some (false, (1 : Surd)) else Turn.ahead pos high x
  (firstBy (key ·.1) (corners.filter fun (_, h) => h.all (· == high))).map (·.1)

end LeanKernel
