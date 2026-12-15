# leancad

[![CI](https://github.com/netrondev/leancad/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/netrondev/leancad/actions/workflows/ci.yml?query=branch%3Amain)
[![brep-bench](https://netrondev.github.io/leancad/badges/leancad.svg)](https://netrondev.github.io/leancad/kernel.html?k=leancad)

A small B-rep kernel in Lean.

An experiment: a CAD kernel written in Lean 4 that works in exact numbers wherever sums of square
roots can say a thing. There no test has a tolerance, and a solid's volume and area come out in
closed form, such as `250·√2 + 8000/3·π - 6750·acos(1/3)`. Where they cannot, as on the curve two
askew cylinders share, the curve is kept as what defines it and followed in floating point (see
[Where it is not exact](#where-it-is-not-exact)). What it cannot do it refuses, saying why.

```
lake build                        # the kernel: core Lean, no Mathlib
.lake/build/bin/kernel            # every case; `kernel sphere` those with that word in their name
.lake/build/bin/kernel step DIR   # and each as STEP
lake exe tests DIR                # its own tests; the STEP files they make go into DIR
cd proofs && lake build           # what is proved of it, with Mathlib
```

## How it works

| File | What |
|---|---|
| `Surd.lean` | Numbers: sums of `q √n`, with exact signs, quotients and some roots |
| `Interval.lean`, `Val.lean` | Enclosures; measures in `π`, roots and arc cosines |
| `Surf.lean`, `Curve.lean` | Planes, balls, cylinders, cones, tori, quadrics of revolution, elliptic cylinders; the lines, circles and ellipses they cross in |
| `Trace.lean` | Crossings that are none of these, from the roots one surface's polynomial has on the other's lines or circles |
| `Solid.lean` | A solid as a recipe: within these surfaces, united, met, cut |
| `Brep.lean` | The boundary: each crossing curve cut where a third surface meets it, and each piece told by the signs of exact jets a step to either side |
| `Measure.lean` | Volume and area from the edges (Green, Gauss and Bonnet) |
| `Skin.lean` | Solids grown, shrunk, hollowed and wrapped by a distance |
| `Edit.lean` | Edges bevelled and rounded, sides drafted, faces deleted and moved |
| `Ops.lean`, `Step.lean`, `Cases.lean` | Blocks, balls, extrusion, revolution, placing; STEP; cases of [brep-bench](https://github.com/bmander/brep-bench) |

The trim is the rule of `lean/BRep` in [cadrs](https://github.com/netrondev/cadrs): cut along every crossing, then one decision a piece.
`proofs/Proofs/BRep` holds the files copied from there (`Family`, `Boolean`, `Search`). They
state the theory the kernel follows; nothing yet ties them to its code.

## Options

Where an operation has more than one right answer, which one is wanted is an option. Each is listed here.

### Union: merge parts that touch

`Solid.unite parts merge` brings solids together. `merge` says what becomes of parts that touch
without overlapping. It is `true` if not given.

| The parts share | `merge := true` | `merge := false` |
|---|---|---|
| volume | one body | one body |
| only area: a face, or part of one | one body | a body each |
| only an edge, a line or a point | a body each | a body each |
| nothing | a body each | a body each |

```lean
import LeanKernel
open LeanKernel Solid

def plate := block (vec 0 0 0) (vec 4 4 1)
def post  := block (vec 1 1 1) (vec 2 2 3)     -- stands on the plate

def volumes (merge : Bool) : Res (List String) := do
  return (← (← unite [plate, post] merge).mapM report).map fun r => toString r.volume

#eval volumes true     -- ["18"]: one body
#eval volumes false    -- ["16", "2"]: two
#eval do steps (← unite [plate, post] false) "post"    -- both in one STEP file
```

- Merge where the parts are one piece of material, as a boss on a plate. Keep them apart where they are
  not, as a plug in its hole or the parts of an assembly.
- Overlap carries over: if `A` and `B` each overlap `C`, all three are one body, though `A` and `B` only touch.
- Bodies kept apart share no face, edge or vertex in the STEP file: each is whole, with its own face
  where they touch.
- With `true` what is returned is one recipe, `A ∪ B ∪ …`, even if it is of several bodies: its report is
  of them all, and its STEP file has a solid for each. With `false` there is a recipe to each body.
- `A ∪ B` is the same as `merge := true`.
- One body may still meet itself along an edge or at a point. It stays one, with an edge and a vertex there
  for each side.

## What is proved, and what is not

Proved, on Lean's three standard axioms (`proofs/`):

- `Surd.val_add`, `val_sub`, `val_mul`: the exact numbers add and multiply as the reals they are.
- `box_right`, `boxesCommon_right`, `sphere_right`: for these three cases the volume the kernel
  gives, run inside the proof checker, is the volume of the recipe's set of points as Mathlib
  defines volume.
- `Turns.nonneg`, `neg`, `once`, `low`, `high`: how often a face of a moving body changes from going out
  to going in along a part of an edge told by polynomials. The parts by Bernstein's polynomials count it: never if all
  are on one side, once if they go over once, and else each half is asked.

Not proved: signs, quotients and roots; the enclosures; the trim and the measures in general;
any area; the STEP writer. These are tested, not proved: by brep-bench, and by `Tests.lean`, which
holds parts that touch to their exact volumes and random pairs of solids to laws of volume, and whose
STEP files are checked by Open CASCADE. CI runs both.
[What main passes now](https://netrondev.github.io/leancad/kernel.html?k=leancad), and
[beside the other kernels](https://netrondev.github.io/leancad/).

## Where it is not exact

- A crossing that is no line, circle or ellipse is followed in floating point, good to about 10⁻⁹,
  and so are the corners where such a curve, or a root within a root, is met. Two corners within
  10⁻⁶ of each other are then taken as one, if either is known only nearly. Which pieces are edges
  is still told by the sides of the surfaces, but there with a tolerance.
- A solid with such an edge has no volume in closed form.
- Nothing of this is proved.

Inputs are rounded in two places:

- An angle in degrees other than a multiple of 30 or 45 is taken to 10⁻¹³, as a turn whose cosine
  and sine are both rational (`degrees`).
- A bevel's end that would need a root within a root is moved along its face by at most 10⁻¹⁵
  (`Side.near`).

Apart from the above, all that follows is exact for the input so rounded.

## What it refuses

- Some places where surfaces touch so closely that their sides are not told. One is a cylinder whose flat
  end just touches the side of another ([#2](https://github.com/netrondev/leancad/issues/2)).
- Rounds that run along a chain of edges as one, or meet at a corner, but as balls rolled all
  through a solid (`opened`, `filled`).
- Growing a spheroid or an elliptic cylinder.

There are no splines, helices or sweeps.

## Licence

MIT or Apache-2.0, as you choose.
