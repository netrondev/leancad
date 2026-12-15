# Tolerances (issue #10, item 1): where this is

Work in progress. No tolerance is replaced yet: `oneCorner` and the 576 literals of the form `1e-N` are all still there.
What is here is a prototype in `LeanKernel/Brep.lean`, which only prints what it finds and changes nothing the kernel makes,
and what was measured with it. Take the prints (`dbgTrace`) out, and this folder, before this goes into main.

## The idea

A tolerance is not picked: it is how far off a number may be, worked out beside it. `Near` is a float with that, and its sign
is 0 where it is not told. A corner found nearly then has a doubt of its own (`doubt`): how far along its curve the sign of
the cutting surface is not told. Two corners are one

- near against exact: if the exact one is on the surfaces (`s.side p = 0`), which is decided exactly;
- near against near: if their doubts meet.

`oneCorner` is then not needed, and nothing depends on the part's size.

## What was found

On main, over 611 cases of brep-bench (all but the tumbling Benchy):

- On lines, circles and ellipses, corners taken as one are at most 1.8e-8 apart, those taken as two at least 3.5e-6.
- On followed curves there is no gap: distances run from 1e-9 to 1e-3, and 1e-6 goes through the middle of them.
  `lobed-plate-rims` has pairs 0.95e-6 and 1.08e-6 apart at one knot, the first taken as one and the second as two.
- No one distance can be right: corners that are truly one are up to 3e-4 apart (`l-prism-convex-edges`), and others truly two
  only 1.6e-5 (`nist-ctc-03`).
- Size matters. Of the 420 exact cases, made 2^13 times smaller 8 come out with other edges or corners; 2^13 times larger 14
  are refused and 1 comes out otherwise (by `Brep.make`; a STEP file is made at a size near 16, and there 5 differ).

With the prototype, on lines, circles and ellipses (11 cases):

- 199 of 205 exact corners on the surface are within the doubt. The other 6 (an ellipse that touches a torus, in
  `l-prism-convex-edges`) are roots found where there is none, and are to be looked for again.
- All 105 exact corners off the surface are beyond it, by 1e6 times or more.
- Of pairs both near, 250 are within it and 44 beyond it, by 1e6 times or more.

On followed curves it does **not** tell yet: 2480 of 3840 cuts are not where the sign changes, as they are found on the cubics
(good to 2e-9) and not on the two surfaces.

## Next

1. Look for a cut of a followed curve again on its two surfaces, and measure the above once more.
2. `LeanKernel/Tol.lean`: the rounding unit, difference steps and the like, each with a name, a reason and a scale. Then
   `oneCorner`, `nearly` and the cut-offs in `sideNear` and `usesNear` go, and the absolute lengths in `Trace`, `Curve`, `Edit`.
3. Proofs that `Near`'s rules hold; tests that a solid comes out the same at any size; a count in CI of the raw `1e-N`, which
   may only go down.
4. The literals of the sheets (`Net`, `Carry`, `Sweep` and others), most of the 576.

## The scripts

They expect brep-bench, built on the kernel to be measured, in `~/.cache/leancad-tol/bench`.

- `each.py BIN OUT [WORD...]`: makes every case, or those with one of the words in its name, and keeps the file and the prints.
- `doubt.py OUT`, `arcs.py OUT`: tables of the prints, for lines, circles and ellipses, and for followed curves.
- `kinds.py BASE OTHER K`: whether two runs have the same faces, edges and corners, the second 2^K times the size.
