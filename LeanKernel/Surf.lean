import LeanKernel.Val

/-!
# Surfaces

In this file we define points and the surfaces that bound solids. Each surface is the zero set of a polynomial that
is negative inside.

## Main definitions

* `Arith`: the arithmetic in which the surfaces' polynomials are evaluated.
* `Jet`: the position of a point slightly off another, to second order in an arbitrarily small `ε`.
* `Surf`: a surface that bounds a solid.
* `Surf.poly`: the polynomial of a surface.
* `Surf.side`: the side of a surface on which a point lies.
* `Box`, `Place`: the regions where the side of a surface can matter.

## Tags

surface, half-space, quadric, torus, sphere, cone, ellipsoid, offset, polynomial, jet, interval, bounding box
-/

namespace LeanKernel

/-- `Arith α` is the arithmetic in which the surfaces' polynomials are evaluated. Its instances are exact numbers,
jets and interval enclosures. -/
class Arith (α : Type) extends Add α, Sub α, Mul α where
  of : Surd → α

structure V3 (α : Type) where
  x : α
  y : α
  z : α
deriving BEq, DecidableEq, Repr, Inhabited

namespace V3
variable {α : Type} [Arith α]

instance : Add (V3 α) := ⟨fun a b => ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩⟩
instance : Sub (V3 α) := ⟨fun a b => ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩⟩
def dot (a b : V3 α) : α := a.x * b.x + a.y * b.y + a.z * b.z
def cross (a b : V3 α) : V3 α :=
  ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩
def smul (k : α) (a : V3 α) : V3 α := ⟨k * a.x, k * a.y, k * a.z⟩
def of (a : V3 Surd) : V3 α := ⟨Arith.of a.x, Arith.of a.y, Arith.of a.z⟩
end V3

instance : Arith Surd := ⟨id⟩
instance : Arith Iv := ⟨fun x => Iv.ofSurd x⟩
instance : Arith Val := ⟨Val.ofSurd⟩

abbrev P3 := V3 Surd
instance : Neg P3 := ⟨fun a => ⟨-a.x, -a.y, -a.z⟩⟩
def V3.isZero (a : P3) : Bool := a.x.isZero && a.y.isZero && a.z.isZero
def V3.parallel (a b : P3) : Bool := (a.cross b).isZero
/-- `a.along b` holds when `a` and `b` are nonzero and parallel. The zero vector is parallel to every vector, so
`V3.parallel` alone does not exclude it. -/
def V3.along (a b : P3) : Bool := (a.dot b).sign != 0 && a.parallel b
/-- `a.lead` is the first nonzero component of `a`. Dividing by it makes all vectors along one line equal. -/
def V3.lead (a : P3) : Surd := if !a.x.isZero then a.x else if !a.y.isZero then a.y else a.z
def vec (x y z : Surd) : P3 := ⟨x, y, z⟩
instance : ToString P3 := ⟨fun p => s!"({p.x}, {p.y}, {p.z})"⟩

/-- A `Jet` is the polynomial `c₀ + c₁ ε + c₂ ε²` in an arbitrarily small `ε`. It gives the position of a point
slightly off another. -/
structure Jet where
  c0 : Surd
  c1 : Surd
  c2 : Surd
deriving Repr, Inhabited

instance : Arith Jet where
  add a b := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩
  sub a b := ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2⟩
  mul a b := ⟨a.c0 * b.c0, a.c0 * b.c1 + a.c1 * b.c0, a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0⟩
  of c := ⟨c, 0, 0⟩

/-- A `Conic` is the region of the plane where `xx x² + xy x y + yy y² + x x + y y + o` is not positive. -/
structure Conic where
  xx : Surd
  xy : Surd
  yy : Surd
  x : Surd
  y : Surd
  o : Surd
deriving BEq, DecidableEq, Repr, Inhabited

namespace Conic
def list (q : Conic) : List Surd := [q.xx, q.xy, q.yy, q.x, q.y, q.o]
def at_ (q : Conic) (x y : Surd) : Surd := q.xx * x * x + q.xy * x * y + q.yy * y * y + q.x * x + q.y * y + q.o
/-- `q.along k h` is the conic `q` in another height coordinate, where the old height is `k` times the amount by
which the new one exceeds `h`. -/
def along (q : Conic) (k h : Surd) : Conic :=
  ⟨q.xx, q.xy * k, q.yy * k * k, q.x - q.xy * k * h, q.y * k - 2 * q.yy * k * k * h, q.o - q.y * k * h + q.yy * k * k * h * h⟩
/-- `p.same q` is `none` unless the conics `p` and `q` are the same curve. Then it is whether the inside of one is
the outside of the other. -/
def same (p q : Conic) : Option Bool := do
  let l := p.list.zip q.list
  let (a, b) ← l.find? fun (a, b) => !(a.isZero && b.isZero)
  if (a * b).isZero || l.any fun (x, y) => !(x * b - y * a).isZero then none else some (decide ((a * b).sign < 0))
/-- `blend a p b w2` is the conic tangent to the lines from `p` to `a` and to `b` at `a` and `b`, lying between
them and the line from `a` to `b`. It is the rational quadratic with these control points and middle weight `√w2`.
Taking `w2` to be one half turns a right-angled corner into a quarter of an ellipse, and taking it to be 1 gives a
parabola. The negative side is the one away from `p`. -/
def blend (a p b : Surd × Surd) (w2 : Surd) : Conic :=
  -- Each `line` is the linear function that is zero on the line through two of the points and 1 at the third.
  let d := (p.1 - a.1) * (b.2 - a.2) - (p.2 - a.2) * (b.1 - a.1)
  let line := fun (u v : Surd × Surd) => let x := (u.2 - v.2) / d; let y := (v.1 - u.1) / d; (x, y, -(x * u.1 + y * u.2))
  let (f, g, h) := (line p b, line b a, line a p)
  let part := fun (c : Surd × Surd × Surd → Surd) (e : Surd × Surd × Surd → Surd) => c g * e g - 2 * w2 * (c f * e h + e f * c h)
  ⟨part (·.1) (·.1), 2 * part (·.1) (·.2.1), part (·.2.1) (·.2.1), 2 * part (·.1) (·.2.2), 2 * part (·.2.1) (·.2.2), part (·.2.2) (·.2.2)⟩
end Conic

/-- `a.sign` is the sign of the jet `a` for every small enough positive `ε`. It is 0 where its three terms do not
determine it. -/
def Jet.sign (a : Jet) : Int :=
  let s := a.c0.sign
  if s ≠ 0 then s else let s := a.c1.sign; if s ≠ 0 then s else a.c2.sign

inductive Surf where
  /-- The half-space `n · x ≤ d`. -/
  | plane (n : P3) (d : Surd)
  /-- The ball of points within `√r2` of `c`. -/
  | sphere (c : P3) (r2 : Surd)
  /-- The points within `√r2` of the line through `c` along `a`. -/
  | cyl (c a : P3) (r2 : Surd)
  /-- The cone from the apex `c` out along `a`. The number `k2` is the squared tangent of the half angle. -/
  | cone (c a : P3) (k2 : Surd)
  /-- The disc of radius `r` centred `R` out from `c`, revolved about `a`, keeping only the part of it on that side
  of the axis. It is a ring torus where `r < R`, an apple where `r` is larger, and a lemon where `R` is negative. -/
  | torus (c a : P3) (R r : Surd)
  /-- The points no further from the line through `c` along `a` than the square root of `p + q h + s h²`, where `h`
  is the distance along it from `c` in units of `|a|`. These are spheroids, paraboloids and hyperboloids. -/
  | quad (c a : P3) (p q s : Surd)
  /-- The points within the ellipse `c + cos θ u + sin θ w` extruded along `u × w`. -/
  | tube (c u w : P3)
  /-- The points within the parabola `c + t u + t² w`, extruded along `u × w`. -/
  | trough (c u w : P3)
  /-- The points within the cubic `c + t² v + (t³ + b t) w`, on the side `v` points to, extruded along `v × w`.
  Every polynomial cubic in a plane has this form, except those that move at constant speed in some direction, as
  `t, t³` does. -/
  | wall (c v w : P3) (b : Surd)
  /-- The points within the lines from `c` through the ellipse `c + m + cos θ u + sin θ w`, on both sides of `c`.
  This is a possibly oblique cone, represented from `c` out to that ellipse. -/
  | horn (c u w m : P3)
  /-- The points within the ellipsoid with mutually perpendicular semi-axes `u`, `v` and `w`. -/
  | egg (c u v w : P3)
  /-- An ellipsoid as for `egg`, offset outward by `s` times its longest semi-axis, or, for negative `s`, inward by
  that much. Its `u` and `v` have equal length, and `w` is longer if `long` and shorter otherwise. It is represented
  only as far in as its normals do not yet meet, that is for `s` from `-k`, where `k` is the shorter semi-axis's
  square over the longer's. With `v` zero, it is the same offset of the cylinder extruded along `u × w` over the
  ellipse of `u` and `w`, where `u` is the longer. -/
  | husk (c u v w : P3) (long : Bool) (s : Surd)
  /-- The points within `s` times `|u|` of the flat elliptical plate about `c` with semi-axes `u` and `w`, where `u`
  is the longer. -/
  | plate (c u w : P3) (s : Surd)
  /-- The points within the ellipse about `c` with semi-axes `u` and `w`, where `u` is the longer, and, as it rises
  along `a`, further in all round by the length of `u` per length of `a`. The vector `a` is perpendicular to both.
  Below the ellipse, the boundary is further out by as much. -/
  | eave (c u w a : P3)
  /-- The points beside the ellipse about `c` with semi-axes `u` and `w`, where `u` is the longer, that are covered
  by a ball as wide as `a` is long as it rolls round touching the ellipse from inside, or from outside if `outer`,
  together with whatever lies further in that direction at the same heights. The vector `a` is perpendicular to both.
  The ball fits the ellipse where that bends the most, so it is as far again to the ellipse's other side. -/
  | bead (c u w a : P3) (outer : Bool)
  /-- The inside of a conic revolved about `a`. The conic's `x` is the distance from the axis, and its `y` the
  distance along it from `c` in units of `|a|`. -/
  | spun (c a : P3) (q : Conic)
  /-- The inside of a planar cubic revolved about `a`. In terms of `ρ`, the distance from the axis, and `h`, the
  distance along it from `c` in units of `|a|`, the cubic is `o + t² v + (t³ + b t) w`, in the same form as for `wall`. -/
  | lathe (c a : P3) (o v w : Surd × Surd) (b : Surd)
  /-- The points below the saddle `c + x u + y v + x y w`, with `w` pointing up, for any three non-coplanar vectors.
  The surface is represented where `x` and `y` are from -1 to 1. -/
  | saddle (c u v w : P3)
deriving BEq, DecidableEq, Repr, Inhabited

namespace Surf
variable {α : Type} [Arith α]

/-- `shares u v w d` is the triple of coefficients of `d` in the basis of the non-coplanar vectors `u`, `v` and
`w`. -/
def shares (u v w : P3) (d : V3 α) : α × α × α :=
  let k : α := Arith.of (1 / u.dot (v.cross w))
  (k * (V3.of (v.cross w)).dot d, k * (V3.of (w.cross u)).dot d, k * (V3.of (u.cross v)).dot d)

/-- `parallel a b k e` determines where a point lies relative to the parallel, or offset curve, of an ellipse at
distance `√e`. The ellipse's longer semi-axis is 1 and the square of its shorter one is `k`. The point's coordinates,
each divided by the semi-axis along it and squared, are `a`, along the longer, and `b`.

The square of the point's distance is the maximum of `a t / (1 + t) + k b t / (k + t) - t` over `t > -k`, where that
is concave throughout. So it exceeds `e` if that minus `e`, times `(1 + t) (k + t)`, has two roots there. This is a
cubic `-x³ + c₂ x² + c₁ x + c₀` in `x = t + k`, whose third root is below. We return its discriminant, which
determines whether it has three real roots, then whether the point is outside the ellipse, and then `c₂`, `c₁` and
`c₀`. Their signs give the number of positive roots by **Descartes' rule of signs**. -/
def parallel (a b : α) (k : Surd) (e : α) : α × α × α × α × α :=
  let of : Surd → α := Arith.of
  let kb := of k * b
  let c2 := a + kb + of (2 * k - 1) - e
  let c1 := kb * of (1 - 2 * k) - of k * a + (of k - e) * of (1 - k)
  let c0 := kb * of (k * (k - 1))
  (c2 * c2 * (c1 * c1) + of 4 * (c1 * (c1 * c1)) - of 4 * (c2 * (c2 * c2) * c0) - of 18 * (c2 * c1 * c0) - of 27 * (c0 * c0),
    a + b - of 1, c2, c1, c0)

/-- `husked u v w long s d` is `parallel` for a point at offset `d` from a husk's centre. -/
def husked (u v w : P3) (long : Bool) (s : Surd) (d : V3 α) : α × α × α × α × α :=
  let x := Arith.of (1 / u.dot u) * (V3.of u).dot d
  let y := Arith.of (1 / v.dot v) * (V3.of v).dot d
  let z := Arith.of (1 / w.dot w) * (V3.of w).dot d
  if long then parallel (z * z) (x * x + y * y) (u.dot u / w.dot w) (Arith.of (s * s)) else parallel (x * x + y * y) (z * z) (w.dot w / u.dot u) (Arith.of (s * s))

/-- `flat v w d` is the pair of coordinates of `d` along `v` and along `w`, ignoring its component perpendicular to
both. -/
def flat (v w : P3) (d : V3 α) : α × α :=
  let a := v.cross w
  let m := w.cross a
  let n := a.cross v
  (Arith.of (1 / v.dot m) * (V3.of m).dot d, Arith.of (1 / w.dot n) * (V3.of n).dot d)

/-- `turning a q d` writes the conic `q` as `p ρ + q` at a point offset `d` from the origin of its heights. It
returns `p`, `q` and `ρ²`. -/
def turning (a : P3) (q : Conic) (d : V3 α) : α × α × α :=
  let of : Surd → α := Arith.of
  let h := of (1 / a.dot a) * (V3.of a).dot d
  let r2 := d.dot d - of (a.dot a) * (h * h)
  (of q.xy * h + of q.x, of q.xx * r2 + of q.yy * (h * h) + of q.y * h + of q.o, r2)

/-- `lathed a o v w b d` writes a revolved cubic as `p ρ + q` at a point offset `d` from the origin of its heights. It
returns `p`, `q` and `ρ²`, and the profile coordinate along `v` as `x ρ + y`, giving `x` and `y`. In the coordinates `X`
along `v` and `Y` along `w`, its polynomial is `Y² - X (X + b)²`. -/
def lathed (a : P3) (o v w : Surd × Surd) (b : Surd) (d : V3 α) : α × α × α × α × α :=
  let of : Surd → α := Arith.of
  let h := of (1 / a.dot a) * (V3.of a).dot d
  let r2 := d.dot d - of (a.dot a) * (h * h)
  let k := 1 / (v.1 * w.2 - v.2 * w.1)
  -- The coordinates of `(ρ, h) - o` in the basis `v`, `w`, written as `X ρ + x0` and `Y ρ + y0`.
  let (xr, x0) := (of (k * w.2), of (-(k * o.1 * w.2)) - of (k * w.1) * (h - of o.2))
  let (yr, y0) := (of (-(k * v.2)), of (k * v.1) * (h - of o.2) + of (k * v.2 * o.1))
  let q := x0 + of b
  (of 2 * (yr * y0) - xr * xr * xr * r2 - xr * (of 2 * x0 * q + q * q),
    yr * yr * r2 + y0 * y0 - xr * xr * r2 * (x0 + of 2 * q) - x0 * q * q, r2, xr, x0)

/-- `latheAt o v w b rho h` is the parameter `t` of the point `(ρ, h)` on a revolved cubic's profile. It is `none` where
the cubic crosses itself. -/
def latheAt (o v w : Surd × Surd) (b rho h : Surd) : Option Surd :=
  let det := v.1 * w.2 - v.2 * w.1
  let q := (rho - o.1, h - o.2)
  let (x, y) := ((q.1 * w.2 - q.2 * w.1) / det, (v.1 * q.2 - v.2 * q.1) / det)
  if (x + b).isZero then none else some (y / (x + b))

/-- A `Twin` is a number `x + y √m`. -/
structure Twin (α : Type) where
  x : α
  y : α

def Twin.arith (m : α) : Arith (Twin α) where
  add a b := ⟨a.x + b.x, a.y + b.y⟩
  sub a b := ⟨a.x - b.x, a.y - b.y⟩
  mul a b := ⟨a.x * b.x + m * (a.y * b.y), a.x * b.y + a.y * b.x⟩
  of s := ⟨Arith.of s, Arith.of 0⟩

/-- `rolled x y t k s2` describes a point beside an ellipse, with `x` and `y` along its semi-axes and `t` up, for a
ball `√s2` wide. It returns `parallel` to the path of the ball's centre, `s` off. At that height the ball spans
offsets from `s - s √m` to `s + s √m`, with `m = 1 - t²`, so it also returns the product of the values that decide
those two, which contains no square root, and half their sum. Last come `m` and `t`. -/
def rolled (x y t : α) (k s2 : Surd) : (α × α × α × α × α) × α × α × α × α :=
  let m := Arith.of 1 - t * t
  let v := (@parallel _ (Twin.arith m) ⟨x * x, Arith.of 0⟩ ⟨y * y, Arith.of 0⟩ k ⟨Arith.of s2 * (Arith.of 1 + m), Arith.of (2 * s2)⟩).1
  (parallel (x * x) (y * y) k (Arith.of s2), v.x * v.x - m * (v.y * v.y), v.x, m, t)

/-- `beaded u w a d` is `rolled` for a point at offset `d` from a bead's centre, with its height in units of
`|a|`. -/
def beaded (u w a : P3) (d : V3 α) : (α × α × α × α × α) × α × α × α × α :=
  rolled (Arith.of (1 / u.dot u) * (V3.of u).dot d) (Arith.of (1 / w.dot w) * (V3.of w).dot d) (Arith.of (1 / a.dot a) * (V3.of a).dot d)
    (w.dot w / u.dot u) (a.dot a / u.dot u)

/-- `eaved u w a d` is `parallel` for a point at offset `d` from an eave's centre, against the eave's outline at the
point's height, together with that height in units of `|a|`. -/
def eaved (u w a : P3) (d : V3 α) : (α × α × α × α × α) × α :=
  let x := Arith.of (1 / u.dot u) * (V3.of u).dot d
  let y := Arith.of (1 / w.dot w) * (V3.of w).dot d
  let z := Arith.of (1 / a.dot a) * (V3.of a).dot d
  (parallel (x * x) (y * y) (w.dot w / u.dot u) (z * z), z)

/-- `plated u w s d` is `parallel` for a point at offset `d` from a plate's centre, where the point lies over the
plate's plane, together with a last value. A distance `s` from the plate's rim is, within the plane, a distance of the
square root of that last value, which is positive below that height. -/
def plated (u w : P3) (s : Surd) (d : V3 α) : (α × α × α × α × α) × α :=
  let n := u.cross w
  let x := Arith.of (1 / u.dot u) * (V3.of u).dot d
  let y := Arith.of (1 / w.dot w) * (V3.of w).dot d
  let z := (V3.of n).dot d
  let e := Arith.of (s * s) - Arith.of (1 / (n.dot n * u.dot u)) * (z * z)
  (parallel (x * x) (y * y) (w.dot w / u.dot u) e, e)

/-- `huskSide inner v out c2 c1 c0` is the side of a parallel from the signs of the five values of `parallel`, where
`inner` is set for a parallel inside the ellipse. Where the cubic has a double root at zero, the parallel's zero set
has an isolated point that is not part of it, unless no root is above zero. -/
def huskSide {σ : Type} [Neg σ] [OfNat σ 0] [OfNat σ 1] [DecidableEq σ] (inner : Bool) (v out c2 c1 c0 : σ) : σ :=
  let lone := v = 0 ∧ c1 = 0 ∧ c0 = 0
  let far := if c2 = 1 ∨ c1 = 1 then (if lone then 1 else v) else if lone then 0 else -1
  if inner then (if out = 0 ∨ out = 1 then 1 else -far) else if out = 1 then far else -1

/-- `s.poly p` is the value at `p` of the polynomial of the surface `s`. A cone's polynomial covers both nappes,
and `side` distinguishes them. -/
def poly (s : Surf) (p' : V3 α) : α :=
  let of : Surd → α := Arith.of
  let p := p'
  match s with
  | plane n d => (V3.of n).dot p - of d
  | sphere c r2 => let w := p - V3.of c; w.dot w - of r2
  | cyl c a r2 =>
    let w := p - V3.of c
    let h := (V3.of a).dot w
    w.dot w - of (1 / a.dot a) * (h * h) - of r2
  | cone c a k2 =>
    let w := p - V3.of c
    let h := (V3.of a).dot w
    w.dot w - of ((1 + k2) / a.dot a) * (h * h)
  | torus c a R r =>
    let w := p - V3.of c
    let h := (V3.of a).dot w
    let w2 := w.dot w
    let s := w2 + of (R * R - r * r)
    s * s - of (4 * R * R) * (w2 - of (1 / a.dot a) * (h * h))
  | quad c a p q s =>
    let w := p' - V3.of c
    let h := of (1 / a.dot a) * (V3.of a).dot w
    w.dot w - of (a.dot a + s) * (h * h) - of q * h - of p
  | tube c u w =>
    let v := p' - V3.of c
    let a := u.cross w
    let m := w.cross a
    let n := a.cross u
    let x := of (1 / u.dot m) * (V3.of m).dot v
    let y := of (1 / w.dot n) * (V3.of n).dot v
    x * x + y * y - of 1
  -- On the cubic, `x = t²` and `y = t (x + b)`.
  | wall c v w b =>
    let (x, y) := flat v w (p' - V3.of c)
    y * y - x * ((x + of b) * (x + of b))
  | trough c u w =>
    let v := p' - V3.of c
    let a := u.cross w
    let m := w.cross a
    let n := a.cross u
    let x := of (1 / u.dot m) * (V3.of m).dot v
    x * x - of (1 / w.dot n) * (V3.of n).dot v
  | horn c u w m =>
    let (x, y, z) := shares u w m (p' - V3.of c)
    x * x + y * y - z * z
  | egg c u v w =>
    let d := p' - V3.of c
    let x := of (1 / u.dot u) * (V3.of u).dot d
    let y := of (1 / v.dot v) * (V3.of v).dot d
    let z := of (1 / w.dot w) * (V3.of w).dot d
    x * x + y * y + z * z - of 1
  | husk c u v w long s => (husked u v w long s (p' - V3.of c)).1
  | eave c u w a => (eaved u w a (p' - V3.of c)).1.1
  | bead c u w a _ => (beaded u w a (p' - V3.of c)).2.1
  | spun c a q => let (p, q, r2) := turning a q (p' - V3.of c); q * q - p * p * r2
  | lathe c a o v w b => let (p, q, r2, _) := lathed a o v w b (p' - V3.of c); q * q - p * p * r2
  -- Its polynomial is the product of those of its two planes. It is zero on the whole plate, and on more besides.
  | plate c u w s => let t := plated u w s (p' - V3.of c); t.1.1 * t.2
  | saddle c u v w =>
    let (x, y, z) := shares u v w (p' - V3.of c)
    z - x * y

/-- `s.second` holds when the polynomial of `s` has degree at most two: a plane, a quadric, or a surface defined by
coordinates that are linear in the point (`shares`, or a dot product with a fixed vector). -/
def second : Surf → Bool
  | plane .. | sphere .. | cyl .. | cone .. | quad .. | tube .. | trough .. | horn .. | egg .. | saddle .. => true
  | _ => false

/-- `spunSide p q v` is the sign of `p ρ + q` for `ρ ≥ 0`, where `v` is the sign of `q² - p² ρ²`. -/
def spunSide {σ : Type} [Neg σ] [OfNat σ 0] [OfNat σ 1] [DecidableEq σ] (p q v : σ) : σ :=
  if v = 0 then (if p = q then q else 0) else if v = 1 then q else p

/-- `twice c R r p` distinguishes a torus's polynomial from the region its tube covers twice. It is negative
there. -/
def twice (c : P3) (R r : Surd) (p : V3 α) : α :=
  let w := p - V3.of c
  w.dot w + Arith.of (R * R - r * r)

/-- `plateSide` is the side for a plate. Over the plate it is decided by the height, and elsewhere by the distance to
its rim. -/
def plateSide {σ : Type} [Neg σ] [OfNat σ 0] [OfNat σ 1] [DecidableEq σ] (v out c2 c1 c0 e : σ) : σ :=
  if out = 1 then huskSide false v 1 c2 c1 c0 else -e

/-- `eaveSide` is the side for an eave. At the eave's own height it is decided by the ellipse itself, and elsewhere
by a parallel of it. -/
def eaveSide {σ : Type} [Neg σ] [OfNat σ 0] [OfNat σ 1] [DecidableEq σ] (v out c2 c1 c0 z : σ) : σ :=
  if z = 0 then out else huskSide (z = 1) v out c2 c1 c0

/-- `beadSide` is the side for a bead, where `far` is a point's side of the path of the ball's centre, and 1 beyond
it. Nothing beyond the bead's heights, or across the ellipse, is in it. Everything further than the ball's centre is
in it, and of the rest, whatever is further than the nearer of the ball's two ends there. Nearer than the centre, a
point is never beyond the further end, so it is inside where the two are distinguished, and otherwise as both are. -/
def beadSide {σ : Type} [Neg σ] [OfNat σ 0] [OfNat σ 1] [DecidableEq σ] (outer : Bool) (out far n x m t : σ) : σ :=
  let off := if outer then out else -out
  if m = -1 then 1
  else if off = 0 ∧ t = 0 then 0
  else if off = 0 ∨ off = -1 then 1
  else if far = 1 then -1
  else if far = 0 then (if m = 0 then 0 else -1)
  else if n = 1 then (if x = 1 then -1 else 1) else n

/-- `s.side p` is -1 if `p` is inside the solid of the surface `s`, 1 if it is outside, and 0 if it is on the
surface. -/
def side (s : Surf) (p : P3) : Int :=
  let v := (s.poly p).sign
  match s with
  | cone c a _ =>
    let h := (a.dot (p - c)).sign
    if h < 0 then 1 else v
  | torus c _ R r =>
    let k := (twice c R r p).sign
    if R.sign < 0 then (if k < 0 then -v else if k = 0 && v = 0 then 0 else 1) else if k < 0 then -1 else v
  | husk c u v w long s =>
    let (v, o, c2, c1, c0) := husked u v w long s (p - V3.of c)
    huskSide (decide (s.sign < 0)) v.sign o.sign c2.sign c1.sign c0.sign
  | plate c u w s =>
    let ((v, o, c2, c1, c0), e) := plated u w s (p - V3.of c)
    plateSide v.sign o.sign c2.sign c1.sign c0.sign e.sign
  | eave c u w a =>
    let ((v, o, c2, c1, c0), z) := eaved u w a (p - V3.of c)
    eaveSide v.sign o.sign c2.sign c1.sign c0.sign z.sign
  | spun c a q => let (x, y, _) := turning a q (p - V3.of c); spunSide x.sign y.sign v
  -- As for `wall`, no part of the cubic lies where its coordinate along `v` from `o` is negative.
  | lathe c a o g k b =>
    let (x, y, r2, xr, x0) := lathed a o g k b (p - V3.of c)
    if spunSide xr.sign x0.sign (x0 * x0 - xr * xr * r2).sign < (0 : Int) then 1 else spunSide x.sign y.sign v
  -- No part of the curve is behind `c`, but its polynomial may be zero at one point there.
  | wall c x y _ => let (h, _) := flat x y (p - V3.of c); if h.sign < (0 : Int) then 1 else v
  | bead c u w a outer =>
    let ((v, o, c2, c1, c0), n, x, m, t) := beaded u w a (p - V3.of c)
    beadSide outer o.sign (huskSide false v.sign 1 c2.sign c1.sign c0.sign) n.sign x.sign m.sign t.sign
  | _ => v

/-- `s.sideJet p` is `side` for a point `p` moved by an arbitrarily small amount. -/
def sideJet (s : Surf) (p : V3 Jet) : Int :=
  let v := (s.poly p).sign
  match s with
  | cone c a _ =>
    let h : Int := Jet.sign ((V3.of a).dot (p - V3.of c))
    if h < 0 then 1 else v
  | torus c _ R r =>
    let k := (twice c R r p).sign
    if R.sign < 0 then (if k < 0 then -v else if k = 0 && v = 0 then 0 else 1) else if k < 0 then -1 else v
  | husk c u v w long s =>
    let (v, o, c2, c1, c0) := husked u v w long s (p - V3.of c)
    huskSide (decide (s.sign < 0)) v.sign o.sign c2.sign c1.sign c0.sign
  | plate c u w s =>
    let ((v, o, c2, c1, c0), e) := plated u w s (p - V3.of c)
    plateSide v.sign o.sign c2.sign c1.sign c0.sign e.sign
  | eave c u w a =>
    let ((v, o, c2, c1, c0), z) := eaved u w a (p - V3.of c)
    eaveSide v.sign o.sign c2.sign c1.sign c0.sign z.sign
  | spun c a q => let (x, y, _) := turning a q (p - V3.of c); spunSide x.sign y.sign v
  -- As for `wall`, no part of the cubic lies where its coordinate along `v` from `o` is negative.
  | lathe c a o g k b =>
    let (x, y, r2, xr, x0) := lathed a o g k b (p - V3.of c)
    if spunSide xr.sign x0.sign (x0 * x0 - xr * xr * r2).sign < (0 : Int) then 1 else spunSide x.sign y.sign v
  -- No part of the curve is behind `c`, but its polynomial may be zero at one point there.
  | wall c x y _ => let (h, _) := flat x y (p - V3.of c); if h.sign < (0 : Int) then 1 else v
  | bead c u w a outer =>
    let ((v, o, c2, c1, c0), n, x, m, t) := beaded u w a (p - V3.of c)
    beadSide outer o.sign (huskSide false v.sign 1 c2.sign c1.sign c0.sign) n.sign x.sign m.sign t.sign
  | _ => v

def along (p d e : P3) : V3 Jet := ⟨⟨p.x, d.x, e.x⟩, ⟨p.y, d.y, e.y⟩, ⟨p.z, d.z, e.z⟩⟩

/-- `outOf c u w p` is how far `p` is outside the ellipse about `c`, squared, in units where the ellipse is at `1`
from its centre. -/
def outOf (c u w : P3) (p : V3 α) : α :=
  let x := Arith.of (1 / u.dot u) * (V3.of u).dot (p - V3.of c)
  let y := Arith.of (1 / w.dot w) * (V3.of w).dot (p - V3.of c)
  x * x + y * y - Arith.of 1

/-- `s.grad p` is the outward normal of the surface `s` at a point `p` on it, of any length. -/
def grad (s : Surf) (p : P3) : P3 :=
  let o := vec 0 0 0
  let of := fun d => (s.poly (along p d o)).c1
  let g : P3 := ⟨of (vec 1 0 0), of (vec 0 1 0), of (vec 0 0 1)⟩
  match s with
  | torus _ _ R _ => if R.sign < 0 then -g else g
  | spun c a q => let p : Surd := (turning a q (V3.of (p - c))).1; if p.sign > 0 then -g else g
  | lathe c a o v w b => let p : Surd := (lathed a o v w b (V3.of (p - c))).1; if p.sign > 0 then -g else g
  | husk _ _ _ _ _ s => if s.sign < 0 then -g else g
  | bead c u w a outer =>
    let x := outOf c u w (along p o o)
    -- There it only touches the cylinder over the ellipse, and its polynomial has that one's zero twice over.
    if (a.dot (p - c)).isZero && x.c0.isZero then
      let of := fun d => (outOf c u w (along p d o)).c1
      let g : P3 := ⟨of (vec 1 0 0), of (vec 0 1 0), of (vec 0 0 1)⟩
      if outer then -g else g
    else g
  | eave c u w a =>
    let z : Int := (a.dot (p - c)).sign
    if z = 0 then
      -- There its two halves cross, so its polynomial has zero gradient. We use the ellipse's outward normal, tilted
      -- as steeply as the eave rises.
      let of := fun d => (outOf c u w (along p d o)).c1
      let g : P3 := ⟨of (vec 1 0 0), of (vec 0 1 0), of (vec 0 0 1)⟩
      match (g.dot g * u.dot u).root? with
      | some r => g + a.smul (r / a.dot a)
      | none => o
    else if z > 0 then -g else g
  | plate c u w s => let out : Int := (plated u w s (p - V3.of c)).1.2.1.sign; if out ≤ 0 then -g else g
  | _ => g

/-- `s.step p d` is a step from `p` on the surface `s` along the tangent `d`, kept on the surface to second
order. -/
def step (s : Surf) (p d : P3) : V3 Jet :=
  let g := s.grad p
  let o := vec 0 0 0
  let bend := match s with
    | bead c u w a outer =>
      if (a.dot (p - c)).isZero && (outOf c u w (along p o o)).c0.isZero then
        -- It curves as the ellipse does along it, and as the ball does up and down.
        let t := g.cross a
        let k := d.dot t / t.dot t
        let round := (outOf c u w (along p t o)).c2 * (k * k)
        match (g.dot g * a.dot a).root? with
        | some r => (if outer then -round else round) + r * (a.dot d * a.dot d) / (2 * (a.dot a * a.dot a))
        | none => 0
      else (s.poly (along p d o)).c2 / (s.poly (along p g o)).c1 * g.dot g
    | eave c u w a =>
      if (a.dot (p - c)).isZero then
        -- It curves as the ellipse does, by how far `d` goes along the ellipse.
        let t := g.cross a
        let k := d.dot t / t.dot t
        (outOf c u w (along p t o)).c2 * (k * k)
      else (s.poly (along p d o)).c2 / (s.poly (along p g o)).c1 * g.dot g
    -- A polynomial that decreases outward curves the other way.
    | _ => (s.poly (along p d o)).c2 / (s.poly (along p g o)).c1 * g.dot g
  along p d (g.smul (-(bend / g.dot g)))

/-- `s.same t` is `none` unless the surfaces `s` and `t` are the same. Then it is whether one faces the opposite
way. -/
def same (s t : Surf) : Option Bool :=
  match s, t with
  | plane n d, plane m e =>
    if n.along m && (m.smul d - n.smul e).isZero then some (decide ((n.dot m).sign < 0)) else none
  | sphere c r, sphere c' r' => if c == c' && r == r' then some false else none
  | cyl c a r, cyl c' a' r' =>
    if a.along a' && a.parallel (c - c') && r == r' then some false else none
  | cone c a k, cone c' a' k' =>
    if c == c' && a.parallel a' && (a.dot a').sign > 0 && k == k' then some false else none
  | torus c a R r, torus c' a' R' r' =>
    if c == c' && a.along a' && R == R' && r == r' then some false else none
  | quad c a p q s, quad c' a' p' q' s' =>
    if c == c' && a == a' && p == p' && q == q' && s == s' then some false else none
  | tube c u w, tube c' u' w' =>
    let one := fun (a b : P3) => a == b || a == -b
    if ((c - c').dot u).isZero && ((c - c').dot w).isZero && (one u u' && one w w' || one u w' && one w u')
    then some false else none
  | spun c a q, spun c' a' q' =>
    if a.along a' && a.parallel (c - c') then q.same (q'.along (a.dot a' / a'.dot a') (a.dot (c' - c) / a.dot a)) else none
  | bead c u w a outer, bead c' u' w' a' outer' =>
    if c == c' && u == u' && w == w' && (a == a' || a == -a') && outer == outer' then some false else none
  | egg .., egg .. | lathe .., lathe .. | saddle .., saddle .. | trough .., trough .. | wall .., wall .. | horn .., horn .. | husk .., husk .. | plate .., plate .. | eave .., eave .. => if s == t then some false else none
  | _, _ => none

def kind : Surf → String
  | plane .. => "plane" | sphere .. => "sphere" | cyl .. => "cylinder"
  | cone .. => "cone" | torus .. => "torus" | quad .. => "quadric" | tube .. => "elliptic cylinder" | trough .. => "parabolic cylinder" | wall .. => "cubic cylinder" | horn .. => "oblique cone"
  | egg .. => "ellipsoid" | saddle .. => "saddle"
  | husk .. => "parallel of an ellipse" | plate .. => "parallel of an elliptic plate" | eave .. => "slope round an ellipse" | bead .. => "round along an ellipse"
  | spun .. => "turned conic" | lathe .. => "turned cubic"

end Surf

/-- `s.sideIv p` is `some true` if all of the enclosure `p` is shown to be inside the solid of `s`, and
`some false` if all of it is shown to be outside. Otherwise it is `none`. -/
def Surf.sideIv (s : Surf) (p : V3 Iv) : Option Bool :=
  let v := s.poly p
  match s with
  | .cone c a _ =>
    let h := (V3.of a).dot (p - V3.of c)
    if h.hi < 0 || v.lo > 0 then some false else if v.hi < 0 && h.lo > 0 then some true else none
  | .torus c _ R r =>
    let k := Surf.twice c R r p
    if R.sign > 0 then
      if k.hi < 0 || v.hi < 0 then some true else if v.lo > 0 && k.lo > 0 then some false else none
    else if k.lo > 0 || v.hi < 0 then some false else if k.hi < 0 && v.lo > 0 then some true else none
  | .bead c u w a outer =>
    let ((v, o, c2, c1, _), n, x, m, _) := Surf.beaded u w a (p - V3.of c)
    if m.hi < 0 || (if outer then o.hi < 0 else o.lo > 0) then some false
    else if m.lo > 0 && (if outer then o.lo > 0 else o.hi < 0) then
      if v.lo > 0 && (c2.lo > 0 || c1.lo > 0) then some true
      else if v.hi < 0 || (c2.hi < 0 && c1.hi < 0) then
        if n.hi < 0 then some true else if n.lo > 0 then (if x.lo > 0 then some true else if x.hi < 0 then some false else none) else none
      else none
    else none
  | .spun c a q =>
    let (p, q, _) := Surf.turning a q (p - V3.of c)
    if p.hi < 0 && (v.hi < 0 || q.hi < 0) || v.lo > 0 && q.hi < 0 then some true
    else if p.lo > 0 && (v.hi < 0 || q.lo > 0) || v.lo > 0 && q.lo > 0 then some false else none
  | .wall c x y _ => let (h, _) := Surf.flat x y (p - V3.of c); if h.hi < (0 : Rat) || v.lo > 0 then some false else if v.hi < 0 then some true else none
  | .lathe c a o g k b =>
    -- Whether `p ρ + q` is certainly negative, or certainly positive.
    let below := fun (p q v : Iv) => p.hi < 0 && (v.hi < 0 || q.hi < 0) || v.lo > 0 && q.hi < 0
    let above := fun (p q v : Iv) => p.lo > 0 && (v.hi < 0 || q.lo > 0) || v.lo > 0 && q.lo > 0
    let (p, q, r2, xr, x0) := Surf.lathed a o g k b (p - V3.of c)
    let x := x0 * x0 - xr * xr * r2
    if below xr x0 x || above p q v then some false else if above xr x0 x && below p q v then some true else none
  | .eave c u w a =>
    let ((v, o, c2, c1, _), z) := Surf.eaved u w a (p - V3.of c)
    let far := v.lo > 0 && (c2.lo > 0 || c1.lo > 0)
    let near := v.hi < 0 || (c2.hi < 0 && c1.hi < 0)
    if z.lo > 0 then if o.lo > 0 || near then some false else if o.hi < 0 && far then some true else none
    else if z.hi < 0 then if o.hi < 0 || near then some true else if o.lo > 0 && far then some false else none
    else none
  | .plate c u w s =>
    let ((v, o, c2, c1, _), e) := Surf.plated u w s (p - V3.of c)
    if o.hi < 0 then if e.lo > 0 then some true else if e.hi < 0 then some false else none
    else if o.lo > 0 then
      if v.hi < 0 || (c2.hi < 0 && c1.hi < 0) then some true else if v.lo > 0 && (c2.lo > 0 || c1.lo > 0) then some false else none
    else none
  | .husk c u v w long s =>
    let (v, o, c2, c1, _) := Surf.husked u v w long s (p - V3.of c)
    let far := v.lo > 0 && (c2.lo > 0 || c1.lo > 0)
    let near := v.hi < 0 || (c2.hi < 0 && c1.hi < 0)
    if s.sign < 0 then if o.lo > 0 || near then some false else if o.hi < 0 && far then some true else none
    else if o.hi < 0 || near then some true else if o.lo > 0 && far then some false else none
  | _ => if v.hi < 0 then some true else if v.lo > 0 then some false else none

/-- A `Box` is an axis-aligned box. -/
structure Box where
  lo : Rat × Rat × Rat
  hi : Rat × Rat × Rat
deriving BEq, Repr, Inhabited

namespace Box
def point (p : P3) : Box :=
  let x := Iv.ofSurd p.x; let y := Iv.ofSurd p.y; let z := Iv.ofSurd p.z
  ⟨(x.lo, y.lo, z.lo), (x.hi, y.hi, z.hi)⟩
def grow (b : Box) (r : Rat) : Box :=
  ⟨(b.lo.1 - r, b.lo.2.1 - r, b.lo.2.2 - r), (b.hi.1 + r, b.hi.2.1 + r, b.hi.2.2 + r)⟩
def join (a b : Box) : Box :=
  ⟨(min a.lo.1 b.lo.1, min a.lo.2.1 b.lo.2.1, min a.lo.2.2 b.lo.2.2),
   (max a.hi.1 b.hi.1, max a.hi.2.1 b.hi.2.1, max a.hi.2.2 b.hi.2.2)⟩
/-- `a.meet b` is the box common to `a` and `b`, if there is one. -/
def meet (a b : Box) : Option Box :=
  let lo := (max a.lo.1 b.lo.1, max a.lo.2.1 b.lo.2.1, max a.lo.2.2 b.lo.2.2)
  let hi := (min a.hi.1 b.hi.1, min a.hi.2.1 b.hi.2.1, min a.hi.2.2 b.hi.2.2)
  if lo.1 ≤ hi.1 && lo.2.1 ≤ hi.2.1 && lo.2.2 ≤ hi.2.2 then some ⟨lo, hi⟩ else none
def ivs (b : Box) : V3 Iv := ⟨⟨b.lo.1, b.hi.1⟩, ⟨b.lo.2.1, b.hi.2.1⟩, ⟨b.lo.2.2, b.hi.2.2⟩⟩
/-- `b.halves` splits the box `b` in two across its longest side. -/
def halves (b : Box) : List Box :=
  let dx := b.hi.1 - b.lo.1; let dy := b.hi.2.1 - b.lo.2.1; let dz := b.hi.2.2 - b.lo.2.2
  if dy ≤ dx && dz ≤ dx then
    let m := (b.lo.1 + b.hi.1) / 2
    [⟨b.lo, (m, b.hi.2)⟩, ⟨(m, b.lo.2), b.hi⟩]
  else if dz ≤ dy then
    let m := (b.lo.2.1 + b.hi.2.1) / 2
    [⟨b.lo, (b.hi.1, m, b.hi.2.2)⟩, ⟨(b.lo.1, m, b.lo.2.2), b.hi⟩]
  else
    let m := (b.lo.2.2 + b.hi.2.2) / 2
    [⟨b.lo, (b.hi.1, b.hi.2.1, m)⟩, ⟨(b.lo.1, b.lo.2.1, m), b.hi⟩]
end Box

/-- A `Place` is where a surface's side can matter. It lies in a box, if there is one, and on the kept side of some
planes. Each plane is a half-space `n · x ≤ d` in the form `Place.half` gives, and no two have the same `n`. -/
structure Place where
  box : Option Box
  planes : List (P3 × Surd)
deriving BEq, Repr, Inhabited

/-- `Place.half n d` is the half-space `n · x ≤ d` in canonical form, where the first nonzero component of `n` is 1
or -1. Half-spaces facing the same way then share one `n`, and opposite-facing ones have `n` and `-n`. -/
def Place.half (n : P3) (d : Surd) : P3 × Surd := let k := n.lead.abs.inv; (n.smul k, d * k)

/-- `s.short` is the surface `s` with its normal or axis as short as possible, so that what is computed from it
grows no larger than necessary. -/
def Surf.short : Surf → Surf
  | .plane n d => let (n, d) := Place.half n d; .plane n d
  | .cyl c a r2 => .cyl c (a.smul a.lead.abs.inv) r2
  | .cone c a k2 => .cone c (a.smul a.lead.abs.inv) k2
  | .torus c a R r => .torus c (a.smul a.lead.abs.inv) R r
  | s => s

/-- `a.meet b` is the intersection of the places `a` and `b`. It is `none` where it is empty. -/
def Place.meet (a b : Place) : Option Place :=
  -- Of two planes facing the same way, we keep the tighter.
  let narrow := fun (l : List (P3 × Surd)) (n, d) =>
    if l.any (·.1 == n) then l.map fun (m, e) => (m, if m == n && d != e && (d - e).sign < 0 then d else e) else (n, d) :: l
  let planes := b.planes.foldl narrow a.planes
  match a.box, b.box with
  | some x, some y => (x.meet y).map fun z => ⟨some z, planes⟩
  | x, y => some ⟨x.or y, planes⟩

/-- `a.flat` is whether the place `a` has no thickness, because its box has zero width or two of its planes face
opposite ways at the same position. An intersection curve of two surfaces there lies in that plane, and is found as
the plane's own intersection with either surface. Otherwise the two surfaces share only isolated points there. -/
def Place.flat (a : Place) : Bool :=
  (match a.box with
    | some x => x.lo.1 = x.hi.1 || x.lo.2.1 = x.hi.2.1 || x.lo.2.2 = x.hi.2.2
    | none => false) ||
  a.planes.any fun (n, d) => let back := -n; a.planes.any fun (m, e) => m == back && (d + e).sign ≤ 0

/-- `a.bare` is whether the box of `a` is shown to lie entirely beyond one of its planes, so that the place is
empty. -/
def Place.bare (a : Place) : Bool :=
  a.box.any fun b => a.planes.any fun (n, d) => decide ((0 : Rat) < ((Surf.plane n d).poly b.ivs).lo)

/-- `s.told` describes the surface `s` in words, for an error message. -/
def Surf.told : Surf → String
  | .plane n d => s!"a plane ({n} · x = {d})"
  | .sphere c r2 => s!"a sphere (about {c}, r² = {r2})"
  | .cyl c a r2 => s!"a cylinder (about {c} along {a}, r² = {r2})"
  | .cone c a k2 => s!"a cone (from {c} along {a}, tan² = {k2})"
  | .torus c a R r => s!"a torus (about {c} along {a}, {R} and {r})"
  | s => s!"{if "aeiou".contains s.kind.front then "an" else "a"} {s.kind}"

/-- `roomy l` is whether the half-planes `l`, each `x a + y b ≤ d`, leave room between them, that is, whether some
point lies strictly inside all of them. We eliminate one of the two coordinates pairwise, and then the other. -/
def roomy (l : List (Surd × Surd × Surd)) : Bool :=
  let none_ := l.filter (·.1.isZero)
  let up := l.filter (·.1.sign > 0)
  let down := l.filter (·.1.sign < 0)
  let on := none_.map (·.2) ++ up.flatMap fun (x, y, d) => down.map fun (x', y', d') =>
    (y * x' * (-1) + y' * x, d * x' * (-1) + d' * x)
  let flat := on.filter (·.1.isZero)
  if flat.any fun (_, d) => d.sign ≤ 0 then false else
    let hi := (on.filter (·.1.sign > 0)).map fun (y, d) => d / y
    let lo := (on.filter (·.1.sign < 0)).map fun (y, d) => d / y
    match hi, lo with
    | h :: hs, b :: bs =>
      let h := hs.foldl (fun x y => if (y - x).sign < 0 then y else x) h
      let b := bs.foldl (fun x y => if (y - x).sign > 0 then y else x) b
      (h - b).sign > 0
    | _, _ => true

/-- `a.opens n d` is whether the place `a` contains an open part of the plane `n · x = d`. Where it does not, a
curve of the plane there is part of another of the place's own boundary lines. -/
def Place.opens (a : Place) (n : P3) (d : Surd) : Bool :=
  let x := n.cross (vec 1 0 0)
  let y := n.cross (vec 0 1 0)
  let u := if (x.dot x - y.dot y).sign ≥ 0 then x else y
  let w := n.cross u
  let o := n.smul (d / n.dot n)
  roomy ((a.planes.filter fun (m, _) => !m.parallel n).map fun (m, e) => (m.dot u, m.dot w, e - m.dot o))

end LeanKernel
