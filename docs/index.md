# leancad

leancad is a boundary representation (B-rep) CAD kernel written in Lean 4. This page covers how to build and use it,
what is proved about it, and where it is not exact. The [README](https://github.com/netrondev/leancad#readme) has an
introduction, an example and an overview of the files.

## Building

* To build the kernel, which needs only Lean, run `lake build`.
* To run every example case, run `.lake/build/bin/kernel`. Pass a word, as in `kernel sphere`, to run only the cases
  whose names contain it, and `kernel step DIR` to also write each case to `DIR` as STEP.
* To run the tests, run `lake exe tests DIR [N]`. This runs `N` of the 1000 random pairs (CI uses 100) and writes the
  STEP files to `DIR`.
* To check the proofs, which need Mathlib, run `lake build` in `proofs/`.

## Using leancad as a dependency

Add one of the following to your `lakefile.toml`, on the Lean version given in `lean-toolchain`:

```toml
# The kernel alone, which needs nothing but Lean.
[[require]]
name = "leancad"
git = "https://github.com/netrondev/leancad"
rev = "main"

# The kernel with its proofs, which brings in Mathlib.
[[require]]
name = "leancad_proofs"
git = "https://github.com/netrondev/leancad"
rev = "main"
subDir = "proofs"
```

Then `import LeanKernel`, or `import Proofs.Recipe` for `volume_mem`, `fit` and `boxed`.

## Proofs

Every solid also defines a set of points, `s.body : Set (Fin 3 → ℝ)`, so Mathlib's sets and measures apply to it. The
package in `proofs/` connects the two. For the Menger sponge from the README's example, in [`proofs/Proofs/Sponge.lean`](https://github.com/netrondev/leancad/blob/main/proofs/Proofs/Sponge.lean):

```lean
import Proofs.Recipe
import Examples.Sponge
open LeanKernel Solid MeasureTheory Examples

theorem bounds_run : ((spongeInBall 1).volumeBetween 8).any (fun b => 14 ≤ b.1 && b.2 ≤ 21) = true := by decide +kernel

theorem volume_in_ball : volume.real (spongeInBall 1).body ∈ Set.Icc (14 : ℝ) 21 := by
  have h := volume_mem (by unfold spongeInBall; fit) (by unfold spongeInBall; boxed) 8 bounds_run
  exact_mod_cast h
```

Here `volume` is Mathlib's Lebesgue measure. `volumeBetween` bisects space to find a lower and an upper bound for the
volume, `decide +kernel` has Lean's kernel evaluate it, and `volume_mem` proves that the bounds are correct. The tactics
`fit` and `boxed` discharge the side conditions for recipes built from blocks, balls, cylinders and tori (`ring`). The
proof uses only Lean's three standard axioms. The closed forms in the README's table are computed by the kernel; their
correctness is so far proved only for [a few solids](#what-is-proved), and this is not one of them.

## Trimming

Trimming follows `lean/BRep` in [cadrs](https://github.com/netrondev/cadrs): we split along every intersection curve and
then decide once for each piece whether to keep it. `proofs/Proofs/BRep` contains the files copied from there
(`Family`, `Boolean`, `Search`). They state the theory that the kernel follows, but nothing connects them to the
kernel's code yet.

## Options

Where an operation has more than one correct result, an option selects which one is returned. All options are listed
here.

### Union: merging parts that touch

`Solid.unite parts merge` combines solids. The flag `merge`, which defaults to `true`, determines what happens to parts
that touch without overlapping.

| The parts share | `merge := true` | `merge := false` |
|---|---|---|
| volume | one body | one body |
| only area (a face, or part of one) | one body | separate bodies |
| only an edge, a line or a point | separate bodies | separate bodies |
| nothing | separate bodies | separate bodies |

```lean
import LeanKernel
open LeanKernel Solid

def plate := block (vec 0 0 0) (vec 4 4 1)
def post  := block (vec 1 1 1) (vec 2 2 3)     -- stands on the plate

def volumes (merge : Bool) : Res (List String) := do
  return (← (← unite [plate, post] merge).mapM report).map fun r => toString r.volume

#eval volumes true     -- ["18"]: one body
#eval volumes false    -- ["16", "2"]: two bodies
#eval do steps (← unite [plate, post] false) "post"    -- both in one STEP file
```

* Merge parts that are one piece of material, such as a boss on a plate. Keep apart parts that are not, such as a plug
  in its hole or the parts of an assembly.
* Overlap is transitive: if `A` and `B` both overlap `C`, all three form one body, even if `A` and `B` only touch.
* Separate bodies share no face, edge or vertex in the STEP file. Each is closed on its own, with its own face where they
  touch.
* With `true` the result is a single recipe `A ∪ B ∪ …`, even when it has several bodies. Its report covers all of
  them, and its STEP file contains one solid per body. With `false` the result is one recipe per body.
* `A ∪ B` is the same as `merge := true`.
* A single body may still touch itself along an edge or at a point. It remains one body, with an edge and a vertex there
  for each side.

## What is proved

The following are proved in `proofs/`, using only Lean's three standard axioms.

* `Surd.val_add`, `val_sub`, `val_mul`: exact numbers add and multiply as the real numbers they represent, nested roots
  included, provided no root is taken of a negative number.
* `Surd.sign_spec`, `lt_spec`, `le_spec`, `beq_spec`: the kernel's signs and comparisons are correct, both from the fast
  check at fixed precision and from the full recursion.
* `Surd.inv_spec`, `div_spec`, `sqrt_spec`, `root_spec`: division is correct, and a root that is found is a root. These
  and the results on signs assume the number is `Fit`; integers and rationals are, and every one of these operations
  preserves it.
* `Iv.ofSurd_spec`, `piTo_spec`, `atan_spec`, `acos_spec`, `acosh_spec` and related lemmas: each enclosure contains its
  number, at any requested precision.
* `Val.add_spec`, `sub_spec`, `mul_spec`, `encloseTo_spec`: closed-form measures in $\pi$, arc cosines and logarithms
  add and multiply as the real numbers they represent, and lie in their enclosures, at any requested precision.
* `Swing.enclose_spec`: the same holds for the elliptic integrals $\int \sqrt{p \cos^2 θ + q \cos θ + r}\,dθ$ in them,
  and for their weighted forms. On each span the integral is that of its power series up to the next even term
  (`span_integral`, by **Taylor's theorem**), and the kernel's series are those of the function (`Series.mul_spec`,
  `div_spec`, `sqrt_spec`). It holds at any precision and however near 1 a weight's `k` is. Where the integrand's peak
  is too narrow for as many halvings as there are bits to reach (`Swing.reaches`), the enclosure is wide.
* `rootSum_spec`: the closed form for the area of a spheroid, paraboloid or hyperboloid equals the integral
  $\int \sqrt{a h^2 + b h + c}\,dh$. `ringTo_spec` proves the same for the area of a torus and part of its volume.
  That these areas are given by those integrals is not proved.
* `hull_holds`, `slidHull_holds`: the solid that `hull` builds contains the convex hull of its points, and the solid
  that `slidHull` builds contains every position a vertex passes through as it slides. That neither contains more than
  this is not yet proved.
* `same_plane`, `same_sphere`, `same_cyl`, `same_cone`, `same_torus`: when `Surf.same` finds that two such surfaces
  coincide, every point lies on the same side of both, or, for two planes it reports as facing opposite ways, on
  opposite sides.
* `flatSides_spec`, `cornersOf_spec`, `span_spec`: every point of a solid lies in the half-spaces of the planar faces
  read from it; every vertex found lies in all of these half-spaces and on three of their planes that meet only there
  (Cramer's rule); and the heights found for part of a rotation satisfy each face's inequality.
* `relation_spec`, `circled_spec`: the relation that Gaussian elimination finds among the rows of a spline surface holds
  for every row and is not zero; and the circle found through three points has its centre equidistant from all three,
  in their plane.
* `surf_plane`: every point of a spline surface that `Spline.surf` finds planar, where its weight is not zero, lies on
  the plane it returns. De Boor's algorithm, applied to control points that all satisfy a linear condition, gives a
  point that satisfies it too (`flat0_mixed`).
* `touching_flat_spec`: between two planar faces, the circle that a fillet's cross-section follows is tangent to each
  face's line through the edge, and its centre lies at the radius from the point of tangency, along the face's normal.
* `ends_flat`, `on_line`: between two planar faces, a chamfer given by two lengths ends that far along each face, and
  one given by a length and an angle ends on the second face's line through the edge.
* `solidly_spec`: when `solidly` holds, four of the points are not coplanar.
* `quad_poly`, `cyl_poly`, `cone_poly`: the surfaces that bound a full rotation of a solid with planar faces are exactly
  $\rho^2 = p + q h + s h^2$ about the axis: a quadric of revolution in general, a cylinder where this is constant, and a
  cone where it is a perfect square.
* `quadricOf_spec`: the sphere, cylinder, cone or quadric of revolution that `quadricOf` builds from ten coefficients
  has their quadric as its polynomial, up to a nonzero factor.
* `way_line`, `way_parabola`, `way_hyperbola`, `way_cube`, `way_ellipse`: the tangent that `Curve.way` gives at a
  parameter is the derivative of the curve's point with respect to that parameter.
* `bend_parabola`, `bend_hyperbola`, `bend_cube`, `bend_ellipse`: the vector that `Curve.bend` gives is the derivative
  of the tangent divided by the tangent's squared length.
* `turnAt_spec`, `lineAt_spec`: the parameter that `at?` returns for a point on a circle, an ellipse or a line puts the
  curve at that point, and every point of the curve is found, whether or not the half axes are perpendicular.
* `squared_spec`: the semi-axes that `squared` gives for an ellipse belong to the same ellipse: the two given conjugate
  semi-axes rotated together, perpendicular to each other, the longer first.
* `turns_spec`: the points that `Curve.turns` gives on the unit circle where $a \cos θ + b \sin θ + c = 0$ lie on both,
  and every such point is among them unless `a` and `b` are both zero.
* `meet_spec`: where two conics intersect off the axis, `Conic.meet` gives the height and $\rho^2$, and it gives every
  such point unless, at that height, neither conic is a nonconstant polynomial in $\rho$.
* `swept_spec`: `swept` gives the integral of $w(\cos θ) \sqrt{p \cos^2 θ + q \cos θ + r}$, or of the same with the
  sine, over the angles counter-clockwise from one unit vector to another, a full revolution when they coincide.
* `heightAlong_arc`, `heightAlong_whole`: on an edge on an elliptic cylinder, `Face.heightAlong` is the integral of the
  height of the edge's plane above the cylinder's cross-section with respect to the cross-section's arc length, between
  the edge's ends or around the full loop. Moved up the axis by that height, the cross-section lies on the plane
  (`lift_on`).
* `heightOver_bow`, `heightCubed_cube`: on an edge on a parabolic or a cubic cylinder, `Face.heightOver` and
  `Face.heightCubed` give the integral of the height of the edge's plane, or of the height along the axis, with respect
  to the cross-section's arc length and to $t^2\,dt$, or to $t$ and to the area the cross-section sweeps; and, where the
  kernel finds the squared speed of the cubic to be a perfect square, the integral with respect to its arc length,
  exactly.
* `footFrame_spec`, `sliceFrom_ellipse`: on an oblique cone with a circular base, the base's semi-axes are rotated
  together so that the second is perpendicular to the offset of the apex, and `Face.sliceFrom` along an elliptical edge
  is $t^2 / 2$ times $\int |g \times g'|\,dθ$ along the base `g`, over a full revolution or between the edge's ends.
* `ellipsoid_spec`: `Val.ellipsoid` is exactly Legendre's area of the ellipsoid with the given semi-axes, its elliptic
  integrals of both kinds being covered by `firstKind_spec` and `secondKind_spec`.
* `sideArea_spec`, `edgeArea_deriv`: the value the kernel gives for each side of a saddle face (`sideArea`, which
  `ruled` adds up) is a closed form whose derivative along the side is the integrand there,
  $\mathit{off}\,(\mathit{far}^3 - \mathit{high}^3) / (\mathit{off}^2 + t^2)$: the rate at which the angle about the
  centre changes along the side, times the area of the saddle within the corresponding distance of the centre. So the
  difference of its values at the two ends is the integral along the side.
* `crossed_cyl`: the intersection curve that `Surf.crossed` gives for a circular cylinder and another surface lies on
  both: at every angle, on either branch, its point is on the cylinder and on the other surface. Along the way:
  `second_quad` (each surface that `Surf.second` accepts is of degree at most two in any frame), `ten_places` and
  `tenAt_spec` (ten values determine such a polynomial), `cylFrame_spec` (the frame about the axis), and
  `alikeWay_spec` and `crossedIn_spec` (the height solved for). Writing this proof revealed that a cubic surface
  (`wall`) was read as a quadric from its ten values, giving a curve that is not on it; such surfaces now go to the
  tracer.
* `crossed_cone`: the same for a cone and a sphere (`crossedCone`): at every angle and on either branch, its point is on
  the cone and on the sphere, provided the cone's axis and slope are not zero.
* `mayBeSquare_of_sq`, `ratio_complete`: the residue test `mayBeSquare` never rejects a perfect square, so above `told`
  `ratio?` finds the ratio of two square roots whenever there is one; the test only saves time.
* `turnOf_spec`: the rational angle that `turnOf` picks between vertices lies on the unit circle, at the point given by
  its half-angle tangent.
* `wayOn_spec`: where the two branches of an intersection curve meet, `Along.wayOn` is $\sigma$ times each coordinate's
  one-sided derivative on the side the curve leaves on (`sqrt_under_sides`: at a double root, $\sqrt{D}$ has derivative
  $g$ to one side and $-g$ to the other, with $g^2 = D''/2$).
* `planeSaddle_spec`: every point of the lines, hyperbola branches and parabola that `planeSaddle` gives for a plane and
  a saddle lies on both (`saddle_both`: a point $c + X u + Y v + X Y w$ of the saddle that is on the plane lies on both).
* `way_coord`, `way_spec`: on a cylinder, the tangent that `Along.way` gives at an angle is the derivative of the
  intersection curve's point there: each coordinate of the point on the branch $m + \sigma \sqrt{D}$ has derivative
  $\sigma$ times the tangent over $2 \sqrt{D}$, so the tangent points counter-clockwise along the upper branch and back
  along the lower one.
* `way_cone`, `way_spec_cone`: the same on a cone, whose points are $c + z\,(e \cos θ + f \sin θ + h k)$: the derivative
  is $(L\,(2 \sqrt{D}\,m' + \sigma D') + L'\,2 \sqrt{D}\,z) / (2 \sqrt{D})$, where $L$ is the ruling and $L'$ its
  derivative, and `Along.way` gives $\sigma$ times its numerator.
* `backs_sound`, `backs_complete`: each angle that `Along.backs` gives, where an intersection curve turns back from one
  branch to the other or the two branches cross, lies on the unit circle at a cosine where the radicand is zero. Within
  a half revolution none where the curve continues is left out: at a simple root of the radicand, or at a double root
  around which it increases on both sides, both angles with that cosine are given.
* `firstBy_spec`, `next_spec`: of the vertices on an intersection curve, `Along.next` gives one on the branch being
  followed with no other on it before it in `Turn.ahead`'s order, a vertex at the starting angle coming last of all.
  `Turn.first` is the same fold (`firstBy`).
* `walk_chain`, `walk_next`, `first_spec`, `ahead_before`: the legs by which `Along.walk` measures a run of an
  intersection curve form one chain from its start to its end, with the branch and the direction of travel at each.
  Each leg goes to whatever comes first after its start, so no angle where the branches meet is skipped, and none where
  they cross comes before it. What comes first is decided by the angle to it in the direction of travel: `Turn.ahead`'s
  order, computed from cosines alone, is the order of the angles.
* `onTurn_spec`, `meets_spec`, `at_spec`: along an intersection curve (`Curve.crossed`), a surface evaluated at the
  half-angle tangent `t` is $A + B w$, with `w` the height above the curve's mean, $w^2 = D$, and `A` and `B` the
  polynomials that `Along.onTurn` and `Wed.split` return. So the curve has a point on the surface exactly where
  $A^2 - B^2 D$, whose roots `Along.meets` isolates, is zero and `D` is nonnegative; and the point that `Along.at` gives
  is the one at $w = \pm\sqrt{D}$ from the mean, on the upper or the lower branch.
* `moment_round`, `moment_whole`, `moment_line`, `moment_bow`, `moment_cube`: `Coedge.moment` on an arc or the whole of
  a circle or an ellipse, and on a piece of a line, a parabola, a hyperbola or a cubic, is half the integral of
  $x \times dx$ along it, forwards or backwards. `heightTurn_round`, `heightTurn_whole`, `turnAbout_round`,
  `turnAbout_whole`: `Face.heightTurn` is the integral of the height along an axis with respect to the angle about it,
  and `Face.turnAbout` is that angle. `log_eq`: `Val.log` is the natural logarithm. `over_spec`: `Poly.over` is the
  integral of the polynomial. `angle_spec`: `Coedge.angle` from one unit vector to another is positive and at most a
  full revolution, with the cosine and sine of the rotation between them.
* `swing_spec`: `Val.swing` computes $\int w(\cos θ) \sqrt{p \cos^2 θ + q \cos θ + r}\,dθ$ between the angles of two
  cosines, for each weight, wherever the radicand is nonnegative between them: as an elliptic integral with the scale
  factored out, taken from either side (`swingAtom_eq`), or in closed form where the radicand is zero at a cosine of ±1
  (`swingHalf_eq`, by the cosine of the half angle) or is constant.
* `firstKind_spec`, `secondKind_spec`: `Val.firstKind` and `Val.secondKind` are Legendre's $F(φ, m)$ and $E(φ, m)$,
  $\int_0^φ dt / \sqrt{1 - m \sin^2 t}$ and $\int_0^φ \sqrt{1 - m \sin^2 t}\,dt$, for $0 \le m \le 1$.
* `rootFirst_spec`: what `Face.rootFirst` adds up between two heights is $\int h \sqrt{a h^2 + b h + c}\,dh$.
  `rootSum_ends`: `Face.rootSum` gives $\int \sqrt{a h^2 + b h + c}\,dh$ also up to a height where the radicand is zero,
  `slant` having no discontinuity there.
* `section_meet_sound`: each point that `Section.meet` gives, as a height and $\rho^2$, lies on both profiles of a
  revolved face, whichever two they are of a horizontal line, a profile $\rho^2 = p + q h + s h^2$, a circle, a conic or
  a cubic. `height_spec`, `slant_spec`, `rounds_spec` and `across_spec`: for a circle with a horizontal line, a line or
  a different circle, and for a line with a conic (unless the conic's polynomial is constant along the line), every
  such point off the axis is found.
* `solved_spec`: the roots that `solved` gives for a nonzero polynomial, with fuel at least its degree, are roots of it,
  and every real root is among them.
* `curve_roots_spec`: the roots that `Curve.roots` gives for $a x^2 + b x + c$ are roots, and every real root is among
  them unless `a` and `b` are both zero.
* `Val.isZero_spec`: a measure that the kernel reports as zero is zero, so a test that checks a volume or an area against
  its formula checks it exactly. `noTurn_spec`: a sum of integer multiples of arc cosines and inverse hyperbolic cosines
  is zero where the rotations they describe compose to the identity and the sum lies within less than one revolution of
  zero.
  `related_spec`, `inSpan_spec`: so is a sum of rational multiples, where it is made of such integer relations, which
  lattice reduction finds and `noTurn` proves (how they are found is not part of the proof).
* `side_spec`, `sideIv_spec`: the side of a surface on which the kernel places a point is correct, for every kind of
  surface, and a result for a whole box holds at every point of it.
* `placed_spec`: after a surface is translated, rotated or scaled, each transformed point lies on the same side as
  before.
* `Brep.tell_spec`, `settle_spec`, `idle_spec`, `faceAt_none`, `faceAt_some`: what the kernel decides about a recipe
  from the known sides holds whatever the unknown sides are, and agrees with the boundary of the solid's point set. The
  last two assume that the given sides hold in a neighbourhood of the point; that the kernel's own steps off an edge
  (`sideJet`) provide this is not proved.
* `Poly.roots_spec`: the roots returned for a polynomial of any degree are exactly its real roots, each once and in
  increasing order. `Alg.sign_spec`, `cmpAt_spec`, `cmp_spec`: the sign of another polynomial at such a root, and
  comparisons with a number or between two roots, are correct. This uses Tarski's generalization of
  **Sturm's theorem**, proved in `Proofs/Sturm.lean`. `lostIn_spec`, `signs_spec`: signs read from rational enclosures
  where they are decided, and exactly only where they are not, are the same signs.
* `meetsLine_spec`, `meetsRound_spec`, `meetsBow_spec`: every intersection point of a line, circle, ellipse, parabola or
  branch of a hyperbola with a surface of any kind is found exactly once, and no other point is returned.
* `wall_spec`, `onCube_spec`: a point lies on a wall along a cubic exactly where the cubic passes, and not wherever the
  cubic's polynomial vanishes. The polynomial whose roots give the intersections of a cubic with a surface is the
  surface's polynomial restricted to the cubic.
* `planeTrough_spec`, `planeTube_spec`: a plane meets a parabolic or elliptic cylinder in exactly the parabola or ellipse
  that the kernel returns. `planePlane_spec`, `planeSphere_spec`: likewise for two planes and their line, and for a plane
  and a sphere and their circle. For other pairs of surfaces it is not yet proved that the curve returned is exactly
  the intersection; `planeSaddle_spec`, `crossed_cyl` and `crossed_cone` above prove only that it lies on both.
* `conic_spec`: a piece of a rational spline that the kernel reads as a circular arc lies on that circle, on the side it
  states, and a piece read as a line segment is straight. Any other piece lies on the conic defined by its control
  points (`blend_spec`).
* `spun_spec`: a point is inside a conic revolved about an axis, according to the kernel, exactly when its distance
  from the axis lies inside the conic.
* `lathe_spec`: likewise, a point is inside a plane cubic revolved about an axis exactly when its distance from the axis
  lies inside the cubic, and points behind the point where the cubic crosses itself are not inside.
* `Num.cmp_spec`: for two points on a line, circle or ellipse, however each was computed, their order is correct, and
  they are identified as one vertex exactly when they are equal. No distance threshold is involved.
* `bounds_spec`: for every recipe, the volume of its part inside a box lies between the two numbers returned by
  `Solid.bounds`. These are computed from the recipe alone, without the boundary. A box that surfaces pass through is
  cut by half-spaces, whose shares of it are exact (`volume_half`) and are combined as the recipe combines them
  (`shares_spec`); boxes that leave too much undecided are halved. `Tests.lean` checks every measured volume against
  these bounds.
* `alone_spec`: if two vertices come from different roots, and the kernel finds that the surfaces meeting at both have
  only one common point near them, the two vertices are equal. When surfaces are tangent at a vertex this is never
  established, and the two vertices are still identified by proximity, which is not proved.
* `volumeBetween_spec`: the same bounds hold for the whole solid when its recipe provides a bounding box. That box
  contains the solid if the boxes of its parts contain them (`extent_spec`), which is proved for blocks, balls, cylinders
  and tori. When `kernel` refuses to measure a solid, it prints these bounds as `volume_between` along with the reason.
* `box_right`, `boxesCommon_right`, `sphere_right`, `cylinder_right`: for these four cases, the volume computed by the
  kernel, evaluated inside the proof checker, equals the Lebesgue measure of the recipe's point set.

The following are not proved: that the kernel never uses a rounded root (some roots are stored as nearby rationals);
where surfaces intersect and what meets them; trimming and measurement in general; any area; and the STEP writer, which
writes non-conic intersection curves and offsets of ellipses as splines within about 10⁻¹¹ of the model size. These are
tested instead, by brep-bench and by `Tests.lean`. The latter checks touching parts against their exact volumes and
random pairs of solids against the laws of volume, and validates its STEP files with Open CASCADE. CI runs `Tests.lean`
on every pull request and brep-bench on every merge to main. The current results for main are on the
[results page](https://netrondev.github.io/leancad/kernel.html?k=leancad), alongside
[those of other kernels](https://netrondev.github.io/leancad/).

### brep-bench cases

`BrepBench/boolean/boxes_cut.lean` is the brep-bench case `boolean/boxes-cut`. It gives the solid, and the volume and
area it must have according to the formulas in the bench. `lake exe tests` checks the kernel against them exactly,
without tolerance: the difference between the kernel's result and the formula must be zero (`Val.isZero`).

```lean
namespace BrepBench.boolean.boxes_cut

/-- One block cut by another. -/
def solid (_ : Unit) : Res Solid := .ok (blockA \ blockB)

def volume (_ : Unit) : Val := 1000 - 250

def area (_ : Unit) : Val := 2 * 75 + 40 * 10
```

To add a case, add a file, then import it and list it in `BrepBench.lean`. Only cases whose measures the bench gives
as formulas, and which the kernel computes exactly, belong here; the full bench covers the rest.

## Where it is not exact

* Two quadrics that intersect in plane curves are handled exactly, using the two planes found in the pencil $s - λ t$.
* The intersection curve of a circular cylinder with a quadric, where the radicand is symmetric about a plane through
  the axis, or of a cone with a sphere, is a curve type of its own (`Along.lean`), with no floating point. A point on it
  is given by an angle about the axis and a branch, and its coordinates are exact. The points where a further surface
  meets it are the roots of one polynomial in the tangent of the half angle, found by `Alg`, each exactly once and in
  order. The vertices where its two branches meet are found from a quadratic in the cosine. Its pieces run from vertex
  to vertex along one branch, in the order of the angles (`ahead_before`), and which pieces become edges is decided
  exactly, by the sides of the surfaces at a point inside each. When a further surface meets it at a point that cannot
  be expressed with square roots, the number of vertices is still exact, and each is at a nearby rational angle, on the
  curve itself.
* Any other intersection curve that is not a line, circle, ellipse, parabola or hyperbola, or a hyperbola whose
  asymptotes require a nested root, is traced in floating point to about 10⁻⁹, as are the vertices where something
  crosses such a curve. When a line, circle or ellipse is crossed at a point that cannot be expressed with square roots,
  the number of vertices is still exact, and each is represented by a nearby rational. Vertices on the same curve of
  this kind are distinguished exactly. Vertices on two different curves, or on a traced curve, are identified within
  `Tol.corner` of the model size if either is approximate. Which pieces become edges is still decided by the sides of
  the surfaces, but with a tolerance. No brep-bench case keeps such an edge: the cases that trace one (intersections
  with a torus) find no part of it within their faces.
* A solid with an intersection curve as an edge is measured exactly, whether the edge is a full loop or runs between two
  vertices expressible with square roots. If a vertex is only approximate, if neither surface is a circular cylinder,
  or on a torus face, there is no exact volume.
* Everything bounded by freeform surfaces: sweeps, helical sweeps, lofts, splines, threads and fillets along chains of
  edges.
* None of this is proved, except that the integrals for such intersections lie in their enclosures.

One input is rounded: an angle in degrees that cannot be expressed with square roots. Multiples of 3°, and their
halves, quarters and so on, are exact. Any other angle, such as 20° or 50°, is replaced by the simplest rotation within
10⁻¹⁶ whose cosine and sine are both rational (`degrees`). Everything after that is exact for the rounded angle, and the
formulas in `BrepBench/` use the same rounding.

### The floating-point tracer and the tested path

This is the state, as of 2026-12-17, of taking the tracer (`traced`, called from `Brep.lean`) off the path that the
tests and the bench exercise ([#10](https://github.com/netrondev/leancad/issues/10)).

Before `Curve.crossed`, a trace on each call of `traced`, with the cases run on one worker, showed that 36 of the 490
cases called the tracer:

* 20 kept no traced edge. These are the torus intersections of fillets (a plane, cylinder or sphere with a torus),
  where the tracer only establishes that nothing crosses within the faces.
* 16 kept traced edges, all of them a cylinder or cone with a quadric: the Viviani cases, crossed, grazing and tangent
  cylinders, `plate-cross-drilled-through-its-holes`, `skew-cylinders-united`, `offset-hole-sphere`, and the saddle
  drums.

`Curve.crossed`, the exact curve of `Along.lean`, replaced these, and since then no case keeps a traced edge. It was
built from what was already there:

1. The parameter is $t = \tan(θ/2)$ about the axis, together with the choice of root. The height is a root of a
   quadratic whose coefficients are polynomials in $t$, as in `Along`, which already measured these curves exactly,
   with a proved walk.
2. Where it meets a third surface is given by a resultant in $t$, handled by `Alg` (exact count and order), with the
   shared root picked out as `Conic.meet` does (`Proofs/Meet.lean`), and as `Surf.meetsRound` does for circles.
3. In the pieces of `Brep.lean`, cuts are compared by their exact numbers, as for circles, and not by `Tol.corner`;
   the sides are evaluated at a piece's midpoint, at a rational $t$ on the correct root.

The tracer is still called, but everything it follows is discarded afterwards, because the curve misses the faces:

* Counted by a `dbgTrace` at the call in `Brep.lean` over all cases, it was called 221 times, never in error, and no
  case kept a traced edge in its body (`b.edges` with `.traced`: 0 of 490). By surface pair: plane and torus 77,
  cylinder and torus 87, torus and sphere 12, cone and torus 16, two tori 5, cone and plane 16, plane and saddle 8. For
  example, the saddle of `saddleDrum` is $z = 10 + xy/8$ over a drum of radius 8, so $|xy| \le 32$ on it, and its planes
  $z = 0, 15, 20$ meet it where $xy = -80, 40, 80$: hyperbolas outside the drum, which the tracer follows inside the
  points' bounding boxes. The exact way to drop these is to compute the curves exactly, so that the exact intersections
  with the other edges find nothing. Attributing calls to cases with `dbgTrace` does not work, because the bench's
  solids are built when the module is initialised; match a call's surfaces against the cases' sources instead.
* After the hyperbolas and parabolas of a plane with a saddle, and a plane's hyperbola on a cone whose asymptotes need
  a nested root, were made exact, it is called 197 times, all with a torus: with a plane 77, a cylinder 87, a sphere
  12, a cone 16 and another torus 5.
* An earlier count, made another way, found 101 calls: 45 a plane parallel to a torus's axis, 55 a cylinder and a
  torus, and 1 two tori.

A box test cannot replace the tracer (tried 2026-12-17). Over each face's bounding box, halved up to 12 times, a box is
cleared when one of the two surfaces has one sign on it, when it lies outside the faces' planes, or when the recipe,
by three-valued sides of all the other surfaces, does not depend on both. This clears only 59 of the 197 calls. In the
others, five to eight other surfaces of a filleted recipe remain undecided in every box left (250 boxes at 10 halvings
for a plane and a torus of radii 2 and 1, cut by an inclined wall). So the traced arcs are genuine candidates, dropped
only by `usesAt` at their points. Removing the tracer requires the intersections with a torus to be computed exactly,
as curves of degree four with their vertices in `Alg`. Clearing the points with `apart` (halving boxes with exact
enclosures) before tracing was also tried: it removes 28 of 129 calls, but slows `fillet/lobed-plate-rims` from 17 s to
62 s and `fillet/nurbs-cylinder-rim` from 2.5 s to 44 s, so it was not kept.

Only traced curves still use floating point on the measured path (`sideNear`, `outward`, `ownSheet`, `usesNear`); the
other floats there write STEP (`Coedge.trail`, `crossedSweep`). The tested path, by imports, is checked in CI by
`.github/floats.py`, which fails if the floats on it grow. It has 26 modules, of which only `Trace`, `Step`, `Fit`,
`Brep`, `Curve`, `Tol` and `Measure` mention floats. `Net` and the sweeps, lofts, moulds and rolls of freeform surfaces
are not on it: every case's recipe consists of surfaces only (`Solid.prim`), and the bench imports none of them.

The next step is the torus intersections. `Along.meets` already handles a surface of any degree, but a torus
intersection is not an `Along`, since its height is not a root of a quadratic along a line; it needs a curve type of
its own, built the same way:

* A plane parallel to a torus's axis is an `Along` without `e`: by the tube's angle $φ$, the curve is at
  $z = r \sin φ$ along the axis, at the plane's distance $K$ from the axis across it, and at
  $w = \pm\sqrt{(R + r \cos φ)^2 - K^2}$ along the plane. But `Along.place` and the exact `turnsAbout` take `e` to be
  a cylinder's, so the two cases must first be told apart.
* A cylinder parallel to a torus's axis, also by the tube's angle: the distance across to the cylinder's axis is
  $(\rho^2 + δ^2 - \rho_c^2) / 2δ$ with $\rho = R + r \cos φ$, and $w^2$ is $\rho^2$ minus its square, of degree four in
  $\cos φ$. Its vertices are then roots of a quartic, in `Alg` rather than `Surd`: either `Turn` over `Alg`, or the
  whole curve as a plane curve $F(t, z) = 0$ described by its discriminant in $z$ (Sturm sequences between its roots),
  which would handle every torus intersection at once.

### Roots that are not expressible with square roots

`Alg.lean` represents such a number exactly, as the unique root of a polynomial between two rationals. This is how the
kernel represents the points where a line meets a surface of any degree, including a torus:

```lean
def ring : Surf := .torus (vec 0 0 0) (vec 0 0 1) 2 1
#eval (ring.meetsLine (vec (1/2) (-4) (1/3)) (vec (1/5) 1 (-(1/10)))).map (·.map fun x => ((x.within 40).decimal? 10).getD "not told")
-- some ["1.1140788286", "6.3619924879"]: two exact intersection points; the decimals are only for display
#eval (ring.meetsLine (vec 3 0 0) (vec 0 1 0)).map (·.map (·.cmpRat 0))
-- some [0]: a tangent line meets the torus once, at exactly 0
```

When a line, circle or ellipse meets a surface at points not expressible with square roots, the boundary uses this to
determine how many intersection points there are and which ones: a tangent curve meets the surface once, and a curve
that misses it is not counted. Each point is still passed on as a nearby rational, however, so a vertex there is only
approximate ([#10](https://github.com/netrondev/leancad/issues/10), item 2).

## What it refuses

* A number whose enclosure is not tight enough for the digits it is written with: 17 places in a STEP file and 20 in a
  report. Reports are recomputed at higher precision first, but not where an elliptic integral in them has a peak too
  narrow for the first precision to reach.
* A face on a ball whose centre is so near the wall of a cylinder or a cone, and not on it, that the first enclosures do
  not tell how much of the ball the face covers. For a ball of radius 1 and a cylinder of radius 2, this is where the
  centre is less than about 2·10⁻³⁰ from the wall. This is a limit on time: more bits can give the right volume, but
  only after many minutes.
* The square root of a negative number.
* Some tangent contacts so close that the kernel cannot determine on which side of each surface a point lies, such as a
  cylinder whose flat end just touches the side of another ([#2](https://github.com/netrondev/leancad/issues/2)).
* Offsetting an elliptic cylinder that has been cut obliquely, and cutting anything defined by an offset of an ellipse
  (a grown or shrunk spheroid or elliptic cylinder, an obliquely cut cylinder that has been grown, or a chamfer or fillet
  along an elliptic rim) other than along or beyond it.
* Offsetting a revolved conic or a revolved plane cubic, cutting one with anything not revolved about the same axis,
  and any cut that would need a polynomial of degree three or more. An outline segment that is a hyperbola.
* A fillet on an elliptic rim wider than its smallest radius of curvature, and a chamfer that reaches past the point
  where the ellipse's normals meet.
* A fillet or chamfer wider than the adjacent faces, an empty outline, a ball or cone of zero size, and any solid whose
  computed boundary does not close.

