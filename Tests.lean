import BrepBench
import LeanKernel.Alg

/-!
# Tests

In this file we collect leancad's own tests. The command `tests DIR` runs them all and writes the STEP files they
produce into the directory `DIR`, for `.github/step.py` to read. Nothing is checked to a tolerance, and each volume must
be exactly its closed form.
-/

open LeanKernel Solid

/-! ### Touching parts, united both with and without merging -/

def at_ (x y z : Int) : P3 := vec (Surd.ofRat x) (Surd.ofRat y) (Surd.ofRat z)
def b (x y z x' y' z' : Int) : Solid := block (at_ x y z) (at_ x' y' z')
def c (x y z x' y' z' r : Int) : Solid := Solid.cylinder (at_ x y z) (at_ x' y' z') (Surd.ofRat r)

structure Contact where
  name : String
  parts : List Solid
  volume : String
  /-- The number of bodies when touching ones are merged, and when they are not. -/
  merged : Nat
  kept : Nat

def contacts : List Contact := [
  ⟨"volume", [b 0 0 0 2 2 2, b 1 1 1 3 3 3], "15", 1, 1⟩,
  ⟨"face", [b 0 0 0 1 1 1, b 1 0 0 2 1 1], "2", 1, 2⟩,
  ⟨"part of a face", [b 0 0 0 2 2 2, b 2 1 1 4 3 3], "16", 1, 2⟩,
  ⟨"edge", [b 0 0 0 1 1 1, b 1 1 0 2 2 1], "2", 2, 2⟩,
  ⟨"part of an edge", [b 0 0 0 1 1 2, b 1 1 1 2 2 3], "4", 2, 2⟩,
  ⟨"point", [b 0 0 0 1 1 1, b 1 1 1 2 2 2], "2", 2, 2⟩,
  ⟨"apart", [b 0 0 0 1 1 1, b 3 0 0 4 1 1], "2", 2, 2⟩,
  ⟨"one within the other", [b 0 0 0 3 3 3, b 1 1 1 2 2 2], "27", 1, 1⟩,
  ⟨"the same twice", [b 0 0 0 1 1 1, b 0 0 0 1 1 1], "1", 1, 1⟩,
  ⟨"a ring of four by faces and volume", [b 0 0 0 3 1 1, b 2 0 0 3 3 1, b 0 2 0 2 3 1, b 0 1 0 1 2 1], "8", 1, 3⟩,
  ⟨"itself along an edge", [b 0 0 0 1 1 1, b 1 1 0 2 2 1, b 0 0 (-1) 2 2 0], "6", 1, 3⟩,
  ⟨"four of eight cubes", [b 0 0 0 1 1 1, b 1 1 0 2 2 1, b 1 0 1 2 1 2, b 0 1 1 1 2 2], "4", 4, 4⟩,
  ⟨"three wedges about an edge", [extrude [(0, 0), (2, 0), (2, 1)] 0 1, extrude [(0, 0), (0, 2), (-1, 2)] 0 1,
    extrude [(0, 0), (-2, -1), (-1, -2)] 0 1], "7/2", 3, 3⟩,
  ⟨"a wedge on its edge on a plate", [b (-2) (-1) 0 2 0 1, extrude [(0, 0), (1, 1), (-1, 1)] 0 1], "5", 2, 2⟩,
  ⟨"a plug in its hole", [b (-2) (-2) 0 2 2 1 \ c 0 0 (-1) 0 0 2 1, c 0 0 0 0 0 1 1], "16", 1, 2⟩,
  ⟨"a ball in its socket", [b (-2) (-2) (-2) 2 2 0 \ ball (at_ 0 0 0) 1, ball (at_ 0 0 0) 1], "32 + 2/3·π", 1, 2⟩,
  ⟨"balls at a point", [ball (at_ 0 0 0) 1, ball (at_ 2 0 0) 1], "8/3·π", 2, 2⟩,
  ⟨"a post on a plate", [b (-2) (-2) 0 2 2 1, c 0 0 1 0 0 3 1], "16 + 2·π", 1, 2⟩,
  ⟨"a cylinder lying on a plate", [b (-2) (-2) 0 2 2 1, c 0 (-1) 2 0 1 2 1], "16 + 2·π", 2, 2⟩,
  ⟨"a bore that just touches a side", [b (-2) (-2) 0 2 1 1 \ c 0 0 (-1) 0 0 2 1], "12 - π", 1, 1⟩,
  ⟨"a bore that cuts a bar in two", [b (-2) (-1) 0 2 1 1 \ c 0 0 (-1) 0 0 2 1], "8 - π", 2, 2⟩,
  ⟨"a pocket that touches a wall from within", [b (-1) (-3) (-3) 2 3 3 \ c 0 (-1) 0 0 1 0 2], "108 - 2·√3 - 16/3·π", 1, 1⟩,
  ⟨"a groove whose edge just comes to a wall", [b 0 (-2) (-2) 2 2 2 \ extrude [(0, 0), (1, -1), (1, 1)] (-1) 1], "30", 1, 1⟩]

/-- A description of what is wrong with the contact case `t`, if anything. -/
def Contact.wrong (t : Contact) (dir : String) (merge : Bool) : IO (Option String) := do
  let made : Res (String × String) := do
    let bodies ← unite t.parts merge
    return (toString (Val.sum ((← bodies.mapM report).map (·.volume))), ← steps bodies t.name)
  match made with
  | .error why => return some s!"refused: {why}"
  | .ok (volume, text) =>
    IO.FS.writeFile s!"{dir}/{t.name.replace " " "-"}-{if merge then "merged" else "kept"}.step" text
    let solids := (text.splitOn "=MANIFOLD_SOLID_BREP(").length + (text.splitOn "=BREP_WITH_VOIDS(").length - 2
    let want := if merge then t.merged else t.kept
    return if volume != t.volume then some s!"volume {volume}, not {t.volume}"
      else if solids != want then some s!"{solids} bodies, not {want}" else none

/-! ### Volume identities on random pairs: `V(A) + V(B) = V(A ∪ B) + V(A ∩ B)`, `V(A) = V(A \ B) + V(A ∩ B)` -/

/-- A random number below `n`, together with the next state. We use xorshift, so the pairs are the same on every run. -/
def draw (n : Nat) : StateM UInt64 Nat := modifyGet fun (s : UInt64) =>
  let s := s ^^^ (s <<< 13); let s := s ^^^ (s >>> 7); let s := s ^^^ (s <<< 17)
  ((s >>> 11).toNat % n, s)

/-- A block, a cylinder or cone along an axis, or a ball or torus about one, with small integer dimensions so that they
often only touch. -/
def shape : StateM UInt64 (String × Solid) := do
  let place := return ((← draw 5 : Int) - 2)
  let size := return ((← draw 5 : Int) + 1)
  let (x, y, z) := (← place, ← place, ← place)
  let r := (← draw 3 : Int) + 1
  match ← draw 5 with
  | 0 => let (u, v, w) := (← size, ← size, ← size); return (s!"block {(x, y, z)} + {(u, v, w)}", b x y z (x + u) (y + v) (z + w))
  | 1 =>
    let h ← size
    let (u, v, w) : Int × Int × Int := match ← draw 3 with | 0 => (h, 0, 0) | 1 => (0, h, 0) | _ => (0, 0, h)
    return (s!"cylinder {(x, y, z)} + {(u, v, w)} r {r}", c x y z (x + u) (y + v) (z + w) r)
  | 2 => return (s!"ball {(x, y, z)} r {r}", ball (at_ x y z) (Surd.ofRat r))
  | k =>
    let h ← size
    let (way, a) := match ← draw 3 with | 0 => ("x", at_ 1 0 0) | 1 => ("y", at_ 0 1 0) | _ => ("z", at_ 0 0 1)
    if k = 3 then
      let s ← draw 4
      return (s!"cone {(x, y, z)} + {h} along {way}, r {r} to {s}", frustum (at_ x y z) (at_ x y z + a.smul (Surd.ofRat h)) (Surd.ofRat r) (Surd.ofRat s))
    else return (s!"ring {(x, y, z)} about {way}, {h} and {r}", ring (at_ x y z) a (Surd.ofRat h) (Surd.ofRat r))

/-! ### Polynomial roots, each determined exactly: how many, where, and the signs there -/

def ints (l : List Int) : Poly := Poly.trim (l.map fun (k : Int) => Surd.ofRat k)
def decimals (l : Option (List Alg)) : Option (List String) := l.map fun l => l.map fun x => ((x.within 40).decimal? 10).getD "not told"
def halfTurns (l : Option (List (Bool × Alg))) : Option (List (Bool × String)) :=
  l.map fun l => l.map fun (far, x) => (far, ((x.within 40).decimal? 10).getD "not told")
def nthRoot (p : Poly) (i : Nat) : Alg := (p.roots.getD [])[i]!
/-- The torus swept about `z` by a disc of radius 1 at distance 2 from the centre. -/
def donut : Surf := .torus (at_ 0 0 0) (at_ 0 0 1) 2 1

def rootChecks : List (String × Bool) :=
  let root2 : Surd := Surd.sqrtRat 2
  -- This is `x² - 2√2 x + 1`, whose roots are `√2 - 1` and `√2 + 1`.
  let surds : Poly := ⟨[1, -(root2 + root2), 1]⟩
  let touch := donut.onLine (at_ 3 0 0) (at_ 0 1 0)
  [("x⁴ - x - 1 has two", decimals (ints [-1, -1, 0, 0, 1]).roots == some ["-0.7244919590", "1.2207440846"]),
   ("a root twice is one root", decimals (ints [2, -3, 0, 1]).roots == some ["-2.0000000000", "1.0000000000"]),
   ("eight in a row",
     decimals (ints [40320, -109584, 118124, -67284, 22449, -4536, 546, -36, 1]).roots
       == some ((List.range 8).map fun k => s!"{k + 1}.0000000000")),
   ("none where there is none", decimals (ints [1, 0, 1]).roots == some []),
   ("nothing has no roots to list", (ints []).roots.isNone),
   ("√2 is one number by two polynomials", (nthRoot (ints [-2, 0, 1]) 1).cmp (nthRoot (ints [-4, 0, 0, 0, 1]) 1) == 0),
   ("and above the cube root of 2",
     (nthRoot (ints [-2, 0, 1]) 1).cmp (nthRoot (ints [-2, 0, 0, 1]) 0) == 1
       && (nthRoot (ints [-2, 0, 0, 1]) 0).cmp (nthRoot (ints [-2, 0, 1]) 1) == -1),
   ("the sign of x³ - 2 at √2 and at -√2",
     (nthRoot (ints [-2, 0, 1]) 1).sign (ints [-2, 0, 0, 1]) == 1 && (nthRoot (ints [-2, 0, 1]) 0).sign (ints [-2, 0, 0, 1]) == -1),
   ("numbers with roots in them: √2 - 1 is a root", (nthRoot surds 0).sign ⟨[1 - root2, 1]⟩ == 0),
   ("and √2 + 1 is between 12/5 and 5/2", (nthRoot surds 1).cmpRat (12 / 5) == 1 && (nthRoot surds 1).cmpRat (5 / 2) == -1),
   ("a line through a torus' middle",
     decimals (donut.meetsLine (at_ 0 0 0) (at_ 1 0 0)) == some ["-3.0000000000", "-1.0000000000", "1.0000000000", "3.0000000000"]),
   ("a line askew through a torus",
     decimals (donut.meetsLine (vec (1 / 2) (-4) (1 / 3)) (vec (1 / 5) 1 (-(1 / 10)))) == some ["1.1140788286", "6.3619924879"]),
   ("a line that touches a torus: once, at 0, and not through it",
     match touch.roots with
     | some [x] => x.cmpRat 0 == 0 && x.sign touch.deriv == 0
     | _ => false),
   ("a line that passes a torus by", decimals (donut.meetsLine (at_ 0 0 2) (at_ 1 0 0)) == some []),
   ("a line from √2: the third place is 1 - √2",
     match donut.meetsLine (vec root2 0 0) (at_ 1 0 0) with
     | some [_, _, x, _] => x.sign ⟨[root2 - 1, 1]⟩ == 0 && x.cmpRat 0 == -1
     | _ => false),
   ("a circle aslant through a torus, by the tangents of its half angles",
     halfTurns (donut.meetsRound (at_ 1 0 0) (at_ 2 0 1) (at_ 0 2 0))
       == some [(false, "-0.4589911489"), (false, "0.4589911489"), (true, "-0.3525872612"), (true, "0.3525872612")]),
   ("an ellipse through a torus",
     halfTurns (donut.meetsRound (at_ 0 0 0) (vec 4 0 (1 / 2)) (at_ 0 1 1))
       == some [(false, "-0.7597800023"), (false, "-0.4088334862"), (true, "-0.7597800023"), (true, "-0.4088334862")]),
   ("a circle that touches a torus: once, where it starts",
     match donut.meetsRound (at_ 3 1 0) (at_ 0 (-1) 0) (at_ 0 0 1) with
     | some [(false, x)] => x.cmpRat 0 == 0
     | _ => false),
   ("a circle clear of a torus", halfTurns (donut.meetsRound (at_ 0 0 5) (at_ 1 0 0) (at_ 0 1 0)) == some []),
   ("a circle of a torus lies in it", (donut.meetsRound (at_ 0 0 0) (at_ 3 0 0) (at_ 0 3 0)).isNone),
   ("a line in a plane meets it nowhere in particular", ((Surf.plane (at_ 0 0 1) 0).meetsLine (at_ 0 0 0) (at_ 1 0 0)).isNone)]

/-! ### Enclosures and what they determine -/

def ivChecks : List (String × Bool) :=
  let third := Iv.ofRat (1 / 3)
  [("a decimal of an enclosure that tells its places", (Iv.mk (1 / 3) (1 / 3)).decimal? 3 == some "0.333"),
   ("no decimal of one too wide for them", ((Iv.mk 0 1).decimal? 3).isNone && ((Iv.mk 0 (mkRat 2 1000)).decimal? 3).isNone),
   ("a product by `*` is not rounded", (third * third).lo == 1 / 9 && (third * third).hi == 1 / 9),
   ("and by `mul` is, outward", (Iv.mul third third 4).lo == 1 / 16 && (Iv.mul third third 4).hi == 1 / 8),
   ("no root of what is all below zero", (Iv.sqrt? ⟨-5, -5⟩).isNone),
   ("the root of what only dips below zero starts at zero", (Iv.sqrt? ⟨-1, 4⟩).map (·.lo) == some 0),
   ("π is where it is, to 26 places",
     Iv.pi.lo > mkRat 31415926535897932384626433 (10 ^ 25) && Iv.pi.hi < mkRat 31415926535897932384626434 (10 ^ 25)
       && Iv.pi.hi - Iv.pi.lo < mkRat 1 (10 ^ 26)),
   ("and to 80 by more bits, the last rounded up", ((Iv.piTo 300).decimal? 80) ==
     some "3.14159265358979323846264338327950288419716939937510582097494459230781640628620900"),
   ("the arc tangent of 1 is a quarter of π", (Iv.atan 1).lo * 4 < Iv.pi.hi && Iv.pi.lo < (Iv.atan 1).hi * 4)]

/-! ### Every volume checked against what is proved about it -/

/-- `within s v` is `true` when the volume `v` is possible for the solid `s`, that is, when it lies between two bounds
computed from the recipe alone. The volume is proved to lie between them in `proofs/Proofs/Bounds.lean`. A box is
halved until no more than $2^{-10}$ of the whole is left undecided. How tight the bounds get is a matter of time, never
of whether they hold. Where the recipe gives no box, we use the bounding box of its boundary. -/
def within (s : Solid) (v : Val) : Bool :=
  match s.extent <|> (Brep.make s).toOption.bind Brep.extent with
  | none => false
  | some box =>
    let (lo, hi) := s.bounds (box.volume / (2 ^ 10 : Nat)) 10 box
    let v := v.enclose
    v.hi ≥ lo && v.lo ≤ hi

/-! ### brep-bench cases, checked against the formulas it gives for them -/

/-- A description of what is wrong with the case `c`, if anything. Its volume and area must equal the formulas
exactly. -/
def wrong (c : BrepBench.Case) : Option String :=
  match (do let s ← c.solid (); return (s, ← s.report) : Res (Solid × Report)) with
  | .error why => some s!"refused: {why}"
  | .ok (s, r) =>
    if !within s r.volume then some s!"a volume of {r.volume}, which it cannot have" else
    let off := fun (what : String) (got want : Val) => if (got - want).isZero then [] else [s!"{what} {got}, not {want}"]
    match off "volume" r.volume (c.volume ()) ++ (match r.area with
      | some area => off "area" area (c.area ())
      | none => ["no area"]) with
    | [] => none
    | l => some (", ".intercalate l)

/-- Quantities that are exactly zero, and some that only come close to it. -/
def zeroChecks : List (String × Bool) :=
  let acos := Val.acos
  let third := Val.ofSurd (ratio 1 3)
  let long := Val.ofSurd (Surd.ofRat (mkRat 231766162384084 6636914528439987))
  [("acos(7/25) is π less twice acos(3/5)", (acos (ratio 7 25) + 2 * acos (ratio 3 5) - Val.pi).isZero),
   ("and that with parts and roots before it", (Val.ofSurd (root 2) * third * (acos (ratio 7 25) + 2 * acos (ratio 3 5) - Val.pi)).isZero),
   ("and with a power of π", (Val.pi * (acos (ratio 7 25) + 2 * acos (ratio 3 5) - Val.pi)).isZero),
   ("a full turn is not nothing", !(acos (ratio 7 25) + 2 * acos (ratio 3 5) + Val.pi).isZero),
   ("nor is an angle all but the same", !(acos (ratio 1 3) - acos (Surd.ofRat (1 / 3 + mkRat 1 (10 ^ 60)))).isZero),
   ("nor a small number", !(Val.ofSurd (Surd.ofRat (mkRat 1 (10 ^ 60)))).isZero),
   -- Two relations, `cos 2a = 2cos²a - 1` for `acos(1/3)` and for `acos(3/5)`, one multiplied by a number as long as
   -- `tan 2°`. The integers they scale to are far too large to raise a rotation to, but the relations themselves are not.
   ("two relations in long parts", (long * (acos (ratio 7 25) + 2 * acos (ratio 3 5) - Val.pi) + 2 * acos (ratio 1 3) + acos (ratio 7 9) - Val.pi).isZero),
   ("and not where one is all but so", !(long * (acos (ratio 7 25) + 2 * acos (ratio 3 5) - Val.pi) + 2 * acos (ratio 1 3) + acos (Surd.ofRat (7 / 9 + mkRat 1 (10 ^ 60))) - Val.pi).isZero)]

/-- Exact numbers that are equal, however they were computed. -/
def surdChecks : List (String × Bool) :=
  -- Each prime is larger than the divisors tried when looking for square factors.
  let (p, q) := (54193, 1000003)
  let large := Surd.sqrtRat (p * p * q : Nat)
  let x := root 2 + root 13
  let deep := (3 + x).root?.getD 0
  [("√(p² q) √q = p q", (large * root q - Surd.ofRat (p * q : Nat)).isZero && large * root q == Surd.ofRat (p * q : Nat)),
   ("and over √q, p", large / root q == Surd.ofRat p),
   ("a root of a root, squared", deep * deep == 3 + x && (deep * deep - 3 - x).isZero),
   ("and one over it", (deep * deep.inv - 1).isZero),
   ("a root that is of the same roots is found so", ((1 + x * deep) * (1 + x * deep)).sqrt? == some (1 + x * deep)),
   ("√(5 - √5) √(5 + √5) = 2√5, though each is a root of its own",
     match (5 - root 5).root?, (5 + root 5).root? with
     | some a, some b => a * b == 2 * root 5 && !(a * b - 2 * root 5 - Surd.ofRat (mkRat 1 (10 ^ 60))).isZero
     | _, _ => false),
   ("cos² + sin² = 1 at every third degree and its half",
     (List.range 60).all fun k => let (c, s) := degrees (mkRat (3 * k) 2); c * c + s * s == 1)]

/-- How much a fillet of radius `r` takes off the rim of an ellipse with semi-axes 5 and 3, or, for negative `r`, off
the rim of a hole. It follows from **Pappus's theorem**, since an ellipse's total turning is `2π` whatever its
shape. -/
def ovalRound (r : Surd) : Val :=
  (Val.ofSurd (r * r)) * (1 - Val.pi / 4) * BrepBench.oval 5 3 - Val.ofSurd (2 * r * r * r) * Val.pi * (5 / 6 - Val.pi / 4)

/-- An ellipse with semi-axes 5 and 3 centred at `(R, h)`, revolved. -/
def ovalRing (R h : Surd) : Res Solid :=
  revolvePath (R + 5, h) [.bend (R + 5, h + 3) (1 / 2) (R, h + 3), .bend (R - 5, h + 3) (1 / 2) (R - 5, h),
    .bend (R - 5, h - 3) (1 / 2) (R, h - 3), .bend (R + 5, h - 3) (1 / 2) (R + 5, h)]

/-- The region under the arch of the cubic with poles `(0, 0)`, `(0, 3)`, `(3, 3)` and `(3, 0)`, 27/5 in area, from
the floor to a plane. -/
def arch (n : P3) (d : Surd) : Res Solid := do
  let wall ← cubicWall (vec 0 0 0) (vec 0 3 0) (vec 3 3 0) (vec 3 0 0) (vec 0 0 1) (vec (3 / 2) 1 0)
  return prim [wall, (.plane (vec 0 (-1) 0) 0, false), (.plane (vec 0 0 (-1)) 0, false), (.plane n d, false)] (some ⟨(0, 0, 0), (3, 3, 2)⟩)

/-- Volumes worked out by hand. -/
def handChecks : List (String × Res Solid × Val) :=
  let leaning : Solid := prim [(.cyl (vec 0 0 0) (vec 0 0 1) 9, false), (.plane (vec (-1) 0 (-1)) 10, false), (.plane (vec (-1) 0 1) 0, false)]
    (some ⟨(-3, -3, -13), (3, 3, 3)⟩)
  let n := fun (x : Rat) => Val.ofSurd (Surd.ofRat x)
  let π := Val.pi
  let p := fun (x y : Rat) => ((Surd.ofRat x, Surd.ofRat y) : P2)
  let big := b (-9) (-9) (-9) 9 9 9
  let up := at_ 0 0 1
  let donut := ring (at_ 0 0 0) up 3 1
  let horn := ring (at_ 0 0 0) up 2 2
  let o := p 0 0
  -- These points lie 60° to either side of `-x`, on circles of radius 10 and 5.
  let gap := fun (r s : Rat) => ((Surd.ofRat (-r / 2), Surd.ofRat (s * r / 2) * root 3) : P2)
  let pie := [Leg.arc o true (p 10 0), .to o, .to (p 0 10)]
  let clip := [Leg.arc o false (gap 10 (-1)), .to (gap 5 (-1)), .arc o true (gap 5 1), .to (gap 10 1)]
  let slot := [Leg.arc o true (p (-5) 0), .to (p (-1) 0), .to (p (-1) 3), .to (p 1 3), .to (p 1 0), .to (p 5 0)]
  [("a ring and a bore that touches it, cut", .ok (cuts big [donut, c 0 0 (-9) 0 0 9 2]), n 5832 - n 72 * π - n 6 * π * π),
   ("a spheroid's parallel, turned, twice as large and moved", do
      (← (BrepBench.spheroid 6 3).grown 1).placed (vec 1 2 3) (vec (6 / 5) (8 / 5) 0) (vec (-(8 / 5)) (6 / 5) 0) (vec 0 0 2),
     8 * (144 * π + BrepBench.flatArea + BrepBench.flatBend + 4 * π / 3)),
   ("a spheroid grown in two steps", do (← (BrepBench.spheroid 6 3).grown (1 / 2)).grown (1 / 2),
     144 * π + BrepBench.flatArea + BrepBench.flatBend + 4 * π / 3),
   ("a spheroid grown and shrunk back", do (← (BrepBench.spheroid 6 3).grown 1).shrunk 1, 144 * π),
   ("an elliptic cylinder twice as large and turned, shrunk by 2", do
      (← (BrepBench.ovalDrum 5 3).placed (vec 1 2 3) (vec (6 / 5) (8 / 5) 0) (vec (-(8 / 5)) (6 / 5) 0) (vec 0 0 2)).shrunk 2,
     64 * (16 * π - BrepBench.oval 5 3)),
   ("an elliptic cylinder hollowed", do
      let s := BrepBench.ovalDrum 3 5
      return s \ (← s.shrunk 1), 150 * π - 8 * (16 * π - BrepBench.oval 5 3)),
   ("a cylinder cut aslant, turned and twice as large, grown by 2", do
      let h : Surd := root 2 / 2
      (← (BrepBench.slantCut h h).placed (vec 1 2 3) (vec (6 / 5) (8 / 5) 0) (vec (-(8 / 5)) (6 / 5) 0) (vec 0 0 2)).grown 2,
     8 * BrepBench.steiner (90 * π) (BrepBench.slantArea (root 2 / 2)) (BrepBench.slantBend (root 2 / 2)) 1),
   ("a cylinder cut aslant at both its ends, grown", leaning.grown 1,
     BrepBench.steiner (90 * π) (60 * π + (18 * root 2) * π) (10 * π + (1 / 2 : Surd) * π * BrepBench.oval (3 * root 2) 3) 1),
   ("an elliptic cylinder drawn by its shorter half axis, mirrored, with its upper rim cut back", do
      ((← (BrepBench.ovalDrum 3 5).placed (vec 1 2 3) (vec (3 / 5) (4 / 5) 0) (vec (4 / 5) (-(3 / 5)) 0) (vec 0 0 1)).bevelled
        (fun p => p.z == 13) (fun _ => false) (.two 1 1)),
     150 * π - n (1 / 2) * BrepBench.oval 5 3 + n (1 / 3) * π),
   ("an elliptic cylinder's rims cut back 1 in and 2 along it", (BrepBench.ovalDrum 5 3).bevelled (fun _ => true)
        (fun | .plane .. => true | _ => false) (.two 1 2),
     150 * π - n 2 * BrepBench.oval 5 3 + n (4 / 3) * π),
   ("an elliptic post on a plate, its root filled", do
      (b (-9) (-9) (-2) 9 9 0 ∪ BrepBench.ovalDrum 5 3).bevelled (fun p => p.z == 0 && (p.x * p.x - 81).sign < 0 && (p.y * p.y - 81).sign < 0)
        (fun _ => false) (.two 1 1),
     n 648 + 150 * π + n (1 / 2) * BrepBench.oval 5 3 + n (1 / 3) * π),
   ("an elliptic cylinder drawn by its shorter half axis, mirrored, with its upper rim rounded", do
      ((← (BrepBench.ovalDrum 3 5).placed (vec 1 2 3) (vec (3 / 5) (4 / 5) 0) (vec (4 / 5) (-(3 / 5)) 0) (vec 0 0 1)).filleted (fun p => p.z == 13) 1),
     150 * π - ovalRound 1),
   ("a low elliptic cylinder, its rims rounded until they meet", (BrepBench.ovalDrum 5 3 ∩ halfSpace (vec 0 0 1) 2).filleted (fun _ => true) 1,
     30 * π - 2 * ovalRound 1),
   ("an elliptic pocket in a block, its floor's edge rounded and its rim too", do
      (← (b (-9) (-9) (-9) 9 9 8 \ BrepBench.ovalDrum 5 3).filleted (fun p => p.z == 0 && (p.x * p.x - 81).sign < 0 && (p.y * p.y - 81).sign < 0) 1).filleted
        (fun p => p.z == 8 && (p.x * p.x - 81).sign < 0 && (p.y * p.y - 81).sign < 0) 1,
     n (18 * 18 * 17) - 120 * π + ovalRound 1 - ovalRound (-1)),
   ("a rod cut short of where its rim's elliptic round begins", do return (← BrepBench.pin 5 10 1 3) ∩ halfSpace (vec 0 0 1) 7, 175 * π),
   ("a hole with its rim rounded to a quarter of an ellipse, 1 across the top and 3 down", do
      (b (-9) (-9) 0 9 9 10 \ c 0 0 (-1) 0 0 11 5).blended (fun p => p.z == 10 && (p.x * p.x - 81).sign < 0 && (p.y * p.y - 81).sign < 0)
        (fun | .plane .. => true | _ => false) (.two 1 3) (1 / 2),
     n 3240 - 250 * π - 2 * π * (15 * (1 - π / 4) + 3 * (5 / 6 - π / 4))),
   ("a wall that bends as a parabola, its poles as a circle's", do
     return extrudePath (5, 0) ((← Leg.conics ((5, 0), 1) [((5, 5), 1), ((0, 5), 1)]) ++ [Leg.to (0, 0)]) 0 1, n (125 / 6)),
   ("a notch's inner edge filled by a bevel that grows from 1 to 5 one way and is 2 the other", do
      (b 0 0 0 20 20 10 \ b 10 10 (-1) 21 21 11).bevelledTo (fun p => p.x == 10 && p.y == 10) (fun _ => false) (fun p => .two (1 + p.z * 2 / 5) 2),
     n 3030),
   ("a tipped cube, an edge of it bevelled from nothing to 2 and from 3 to 1", do
      ((← (b 0 0 0 10 10 10).placed (vec 1 2 3) (vec (3 / 5) (4 / 5) 0) (vec (-(4 / 5)) (3 / 5) 0) (vec 0 0 1)).bevelledTo
        (fun p => 3 * p.x + 4 * p.y == 61 && 3 * p.y - 4 * p.x == 52) (fun _ => false) (fun p => let z := p.z - 3; .two (z / 5) (3 - z / 5))),
     n 1000 - n (25 / 3)),
   ("what an elliptic cylinder and a round one as broad share", do
      return (← (BrepBench.ovalDrum 3 2).moved (vec 0 0 (-5))) ∩ c (-9) 0 0 9 0 0 2, n 64),
   ("a square of 60 blended into a disc over it", .ok (BrepBench.squareToRound (3 / 2)), n (28000 * 27 / 8) + n (2250 * 27 / 8) * π),
   ("what is under an arch of a cubic", arch (vec 0 0 1) 2, n (54 / 5)),
   ("the same under a slope", arch (vec (-1 / 3) 0 1) 1, n (81 / 10)),
   ("a tipped box with such an arch cut into it", do
      (b (-1) 0 0 4 3 2 \ (← arch (vec 0 0 1) 2)).placed (vec 1 2 3) (vec (3 / 5) (4 / 5) 0) (vec (-(4 / 5)) (3 / 5) 0) (vec 0 0 1),
     n (30 - 54 / 5)),
   ("a ring of elliptic section", ovalRing 10 0, 300 * π * π),
   ("a box with such a ring in it", do return b (-20) (-20) (-5) 20 20 5 \ (← ovalRing 10 0), n 16000 - 300 * π * π),
   ("half of such a ring", do return (← ovalRing 10 1) ∩ halfSpace (vec 0 0 1) 1, 150 * π * π),
   ("a quarter of an ellipse turned about its own axis", revolvePath (5, 0) [.bend (5, 3) (1 / 2) (0, 3), .to (0, 0), .to (5, 0)], 50 * π),
   ("an outline that a parabola is cut into, turned", revolvePath (10, 0) [.to (20, 0), .to (20, 5), .bend (15, 0) 1 (10, 5)], 1000 * π),
   ("a box with a grown elliptic cylinder in it", do return b (-9) (-9) (-9) 9 9 19 \ (← (BrepBench.ovalDrum 3 5).grown 1),
     n (18 * 18 * 28) - BrepBench.steiner (150 * π) (30 * π + 10 * BrepBench.oval 5 3) (10 * π + (1 / 2 : Surd) * π * BrepBench.oval 5 3) 1),
   ("a ring and a slab on it, cut", .ok (cuts big [donut, b (-9) (-9) 1 9 9 2]), n (5832 - 324) - n 6 * π * π),
   ("a ring and a plate on it, cut as one", .ok (big \ (donut ∪ c 0 0 1 0 0 2 5)), n 5832 - n 25 * π - n 6 * π * π),
   ("a ring and a plug in it, cut as one", .ok (big \ (donut ∪ c 0 0 0 0 0 1 2)), n 5832 - n 4 * π - n 6 * π * π),
   ("a ring with no hole, and a rod down its middle", .ok (horn ∩ c 0 0 (-3) 0 0 3 1),
     n (16 / 3) * π * π - Val.ofSurd (8 * root 3) * π),
   ("three quarters of a disc", .ok (extrudePath (p 0 10) pie 0 1), n 75 * π),
   ("a disc but for a third, less its middle", .ok (extrudePath (gap 10 1) clip 0 1), n 50 * π),
   ("a disc of two arcs, drawn clockwise", .ok (extrudePath (p 5 0) [.arc o false (p (-5) 0), .arc o false (p 5 0)] 0 1), n 25 * π),
   ("a disc of one arc", .ok (extrudePath (p 5 0) [.arc o true (p 5 0)] 0 1), n 25 * π),
   ("half a disc with a slot beyond its chord", .ok (extrudePath (p 5 0) slot 0 1), n (25 / 2) * π - n 6),
   ("three quarters of a disc about an axis out of it",
     revolvePath (p 20 10) [.arc (p 20 0) true (p 30 0), .to (p 20 0), .to (p 20 10)],
     -- By Pappus's theorem, this is the whole disc's volume less the quarter's, whose centroid is 40/3π out.
     n 2 * π * (n 1500 * π - n (1000 / 3))),
   -- This is the part of the disc past the axis, revolved. From `z` up it is `π ∫ (√(25 - z²) - 3)² dz`, up to 4.
   ("a lemon's top", .ok (ring (at_ 0 0 0) up (-3) 5 ∩ b (-9) (-9) 3 9 9 9),
     π * (n (34 - 37 / 3) - n 75 * (Val.acos (Surd.ofRat (3 / 5)) - Val.acos (Surd.ofRat (4 / 5))))),
   ("three quarters of a cylinder", .ok (sector (c 0 0 0 0 0 1 2) 0 (-1)), n 3 * π),
   -- This is a post drafted outward with `tan = 15/8`. At height `z` it is `1 + 15/4 z` wide, starting at `-15/8 z`.
   ("a post leaned far out, and a bar it comes to", do return (← (b 0 0 0 1 1 10).drafted (fun s => match s with | .plane n _ => n.z.isZero | _ => false)
       up 0 (Surd.ofRat (8 / 17)) (Surd.ofRat (-15 / 17))) ∩ b 10 0 8 11 1 9, n 1),
   -- At height `z` its arms are `2 z tan` narrower, and 15 and 20 long less `2 z tan`, where `tan = 20/99`.
   ("an L whose sides all lean in", (extrude [p 0 0, p 20 0, p 20 5, p 5 5, p 5 15, p 0 15] 0 4).drafted
       (fun s => match s with | .plane n _ => n.z.isZero | _ => false) up 0 (Surd.ofRat (99 / 101)) (Surd.ofRat (20 / 101)),
     n (600 - 70 * (20 / 99) * 8 + 4 * (400 / 9801) * (64 / 3))),
   ("a box in two halves, its sides leaning in", (b 0 0 0 5 10 4 ∪ b 5 0 0 10 10 4).drafted
       (fun s => match s with | .plane n _ => n.z.isZero | _ => false) up 0 (Surd.ofRat (4 / 5)) (Surd.ofRat (3 / 5)),
     n (400 - 40 * (3 / 4) * 8 + 4 * (9 / 16) * (64 / 3))),
   ("a cube with a side that only touches an edge, grown", (prim ([(at_ 1 0 0, 10), (at_ 0 1 0, 10), (at_ 0 0 1, 10), (at_ (-1) 0 0, 0), (at_ 0 (-1) 0, 0), (at_ 0 0 (-1), 0), (at_ 1 1 0, 20)].map
         fun (n, d) => (Surf.plane n d, false)) (some ⟨(0, 0, 0), (10, 10, 10)⟩)).sharply 1 fun _ => false, n 1728),
   ("a cone that widens", .ok (frustum (at_ 0 0 0) (at_ 0 0 3) 1 2), n 7 * π),
   ("a cone that does neither", .ok (frustum (at_ 0 0 0) (at_ 0 0 3) 2 2), n 12 * π),
   -- The ball is wider than the step's front is high, so it rides the front's top edge: its centre is √5 out from the
   -- front and 3 above the foot, and it fills the rectangle of sides √5 and 1 beside the front less its disc.
   ("a foot rounded higher than its step, riding the step's top edge",
     filleted (b 0 0 0 20 10 5 ∪ b 0 0 5 10 10 6) (fun p => p.x == 10 && p.z == 5) 3,
     n 1100 + Val.ofSurd (20 * root 5) - n 45 * Val.acos (ratio 2 3)),
   -- A step that faces the other way along `x`, its top edge rounded wider than its front is high: the ball rides the
   -- step's foot, touches the top √3 back from the front, and takes away the triangle of sides √3 and 1 less the part of
   -- its disc beyond the chord of 60°.
   ("a round wider than its step's front, riding the step's foot, the step facing the other way",
     filleted (b 0 0 0 20 10 5 ∪ b 10 0 5 20 10 6) (fun p => p.x == 10 && p.z == 6) 2,
     n 1100 - Val.ofSurd (15 * root 3) + n (20 / 3) * π),
   -- A wall 2 thick and 3 high on a plate, its foot rounded by 4: the ball rides the wall's top edge, √15 out from the
   -- wall and 4 above the plate. The plate's top runs on past the wall's other side, where the mirror image of the ball
   -- about the wall's face would touch it, as far from the foot.
   ("a thin wall's foot rounded wider than the wall is high",
     filleted (b (-10) 0 0 10 10 2 ∪ b (-1) 0 2 1 10 5) (fun p => p.x == 1 && p.z == 2) 4,
     n 460 + Val.ofSurd (35 * root 15) - n 80 * Val.acos (ratio 1 4)),
   -- The same about a post of radius 2 and height 3, rounded by 5: the ball rides the post's rim, √21 out from it.
   ("a post's foot rounded wider than the post is high",
     filleted (b (-10) (-10) 0 10 10 2 ∪ c 0 0 0 0 0 5 2) (fun p => p.z == 2 && (p.x * p.x + p.y * p.y - 4).isZero) 5,
     n 800 + Val.ofSurd (153 + 16 * root 21) * π - Val.ofSurd (50 + 25 * root 21) * π * Val.acos (ratio 2 5)),
   -- A wall whose sides lean out by 1/2 over its height of 3: the ball rides the wall's top edge, √15 out from it, and
   -- its mirror image about the plumb line there is the nearer to the foot.
   ("a leaning wall's foot rounded wider than the wall is high",
     filleted (b (-10) 0 0 10 2 10 ∪ extrude [(-1, 2), (1, 2), (3 / 2, 5), (-3 / 2, 5)] 0 10) (fun p => p.x == 1 && p.y == 2) 4,
     n (965 / 2) + Val.ofSurd (35 * root 15) - n 80 * Val.acos (ratio 1 4)),
   -- A wall standing on a drum of radius 10, one face through the drum's axis: the ball rides that face's top edge, at
   -- `(0, 13)`, and its centre lies 15 from the axis, at `(-√15939, 369) / 26`, where it touches the drum two thirds of
   -- the way out. Its mirror image about the face would touch the drum beyond the wall's other face. The value is that
   -- of the drum and the wall united with the block from the face to that touch less the drum and the ball.
   ("a wall's foot on a drum rounded wider than the wall is high",
     filleted (c 0 0 0 0 10 0 10 ∪ b 0 0 5 2 10 13) (fun p => p.x == 0 && p.z == 10) 5,
     n 260 - Val.ofSurd (40 * root 6) + Val.ofSurd (15 / 2 * root 1771) + n 1000 * π - n 125 * Val.acos (ratio 27 50) -
       n 500 * Val.acos (123 / 325 * root 6 - 1 / 650 * root 1771)),
   -- A wall 3 high that then leans back, on a floor 7/2 wide that then slopes down, its foot rounded by 4: the ball
   -- touches the leaning face just above the wall and rides the floor's end, at `(7/2, 0)`. The value is that of the
   -- solid united with the outline from the foot to both touches less the ball.
   ("a foot rounded past both its faces' ends, touching the face beyond the one and riding the end of the other",
     filleted (extrude [(-3, -5), (19 / 2, -5), (19 / 2, -2), (7 / 2, 0), (0, 0), (0, 3), (-1, 13), (-3, 13)] 0 10)
       (fun p => p.x == 0 && p.y == 0) 4,
     n (182695 / 202) + Val.ofSurd ((2560 / 101 + 320 / 101 * root 101) * (root 101 - 4).root?.getD 0) -
       n 80 * Val.acos (1 - 8 / 101 * root 101)),
   -- A wall 1 thick and 3 high on a ledge 1 wide, its foot rounded by 4: the ball rides the ledge's end, at `(1, 2)`, and
   -- touches the wall √7 above the ledge, short of the wall's top, which it would have to ride were the ledge wide.
   ("a wall's foot on a narrow ledge rounded wider than the ledge, touching the wall below its top",
     filleted (b (-10) 0 0 1 10 2 ∪ b (-1) 0 2 0 10 5) (fun p => p.x == 0 && p.z == 2) 4,
     n 250 + Val.ofSurd (25 * root 7) - n 80 * Val.acos (ratio 3 4)),
   -- The same with a wall 1 high, rounded by 3: the ball rides both the wall's top edge and the ledge's end, its centre
   -- beyond the line between them from the foot, and fills the triangle between them less its disc.
   ("a wall's foot on a narrow ledge rounded wider than both, riding the wall's top and the ledge's end",
     filleted (b (-10) 0 0 1 10 2 ∪ b (-1) 0 2 0 10 3) (fun p => p.x == 0 && p.z == 2) 3,
     n 235 + Val.ofSurd (5 * root 17) - n 45 * Val.acos (ratio 8 9)),
   -- A wall 2 high on a drum of radius 10 that is cut off 11/4 beside it, its foot rounded by 4: the ball rides the
   -- wall's top edge and touches the drum short of where it is cut off, which it would roll past were the wall high.
   -- Its centre is at `(√55/2, 27/2)`. The value is that of the solid united with the block from the wall to that touch
   -- less the drum and the ball.
   ("a wall's foot on a drum cut off beside it rounded wider than the wall is high, touching the drum",
     filleted ((c 0 0 0 0 10 0 10 ∩ block (vec (-20) 0 (-20)) (vec (11 / 4) 10 20)) ∪ b (-2) 0 5 0 10 12)
       (fun p => p.x == 0 && p.z == 10) 4,
     n 240 - Val.ofSurd (40 * root 6) + Val.ofSurd (30 * root 55 + 55 / 8 * root 1479) + n 500 * π -
       n 80 * Val.acos (ratio 17 28) + n 500 * Val.acos (11 / 200 + 3 / 100 * root 986) +
       n 500 * Val.acos (11 / 1120 * root 55 + 27 / 1120 * root 1479))]

/-- Inputs that are not valid solids, or are not supported. Each must be refused, with no value given for it. -/
def refusals : List (String × Res Solid) :=
  let tall := c 0 0 0 0 0 10 5
  [("a wall along a cubic that goes evenly one way", do return prim [← cubicWall (vec 0 0 0) (vec 1 0 0) (vec 2 3 0) (vec 3 3 0) (vec 0 0 1) (vec 1 3 0)] none),
   ("a wall along a cubic on through where it crosses itself", do
     return prim [← cubicWall (vec 0 0 0) (vec 9 6 0) (vec (-6) 6 0) (vec 3 0 0) (vec 0 0 1) (vec 1 1 0)] none),
   ("a spheroid's parallel cut through its middle", do return (← (BrepBench.spheroid 6 3).grown 1) ∩ halfSpace (vec 0 0 1) 0),
   ("two spheroids' parallels that overlap", do
     let s ← (BrepBench.spheroid 6 3).grown 1
     return s ∪ (← s.moved (vec 3 0 0))),
   ("an elliptic cylinder's parallel cut aslant", do return (← (BrepBench.ovalDrum 5 3).shrunk 1) ∩ halfSpace (vec 1 0 1) 4),
   ("an elliptic cylinder's parallel and a rod along it", do
     return (← (BrepBench.ovalDrum 5 3).shrunk 1) \ Solid.cylinder (vec 0 0 (-1)) (vec 0 0 11) 1),
   ("a grown elliptic cylinder cut aslant by its end", do return (← (BrepBench.ovalDrum 5 3).grown 1) ∩ halfSpace (vec 1 0 1) 10),
   ("an elliptic rim cut back past where its normals meet", (BrepBench.ovalDrum 5 3).bevelled (fun p => p.z == 10) (fun _ => false) (.two 2 2)),
   ("an elliptic rim rounded wider than where it bends the most", (BrepBench.ovalDrum 5 3).filleted (fun p => p.z == 10) 2),
   ("an elliptic cylinder with its rim rounded, cut across the round", do
     return (← (BrepBench.ovalDrum 5 3).filleted (fun p => p.z == 10) 1) ∩ halfSpace (vec 0 0 1) (19 / 2)),
   ("an elliptic cylinder with its rim rounded, cut through its middle", do
     return (← (BrepBench.ovalDrum 5 3).filleted (fun p => p.z == 10) 1) ∩ halfSpace (vec 1 0 0) 0),
   ("an elliptic cylinder with its rim cut back, cut through its middle", do
     return (← (BrepBench.ovalDrum 5 3).bevelled (fun p => p.z == 10) (fun _ => false) (.two 1 1)) ∩ halfSpace (vec 1 0 0) 0),
   ("a cylinder cut aslant, grown, and less itself", do
     let s := BrepBench.slantCut (root 2 / 2) (root 2 / 2)
     return (← s.grown 1) \ s),
   ("a spheroid shrunk past its least bend", (BrepBench.spheroid 6 3).shrunk 2),
   ("a hyperbola turned", revolvePath (5, 0) [.bend (5, 5) 4 (0, 5), .to (0, 0)]),
   ("a hyperbola drawn up", .ok (extrudePath (5, 0) [.bend (5, 5) 4 (0, 5), .to (0, 0)] 0 1)),
   ("a ring of elliptic section cut upright", do return (← ovalRing 10 0) ∩ halfSpace (vec 1 0 0) 0),
   ("a rod with its rim rounded to a quarter of an ellipse, halved", do return (← BrepBench.pin 5 10 1 3) ∩ halfSpace (vec 1 0 0) 0),
   ("such a rod grown", do (← BrepBench.pin 5 10 1 3).grown 1),
   ("a bevel that grows round a rim", tall.bevelledTo (fun p => p.z == 10) (fun _ => false) (fun p => .two (1 + p.x / 10) 1)),
   ("a bevel that grows until it is wider than its faces", (b 0 0 0 4 4 10).bevelledTo (fun p => p.x == 0 && p.y == 0) (fun _ => false) (fun p => .two (1 + p.z) 1)),
   ("a ball of radius 0", .ok (ball (at_ 0 0 0) 0)),
   ("a block less a cylinder of no length", .ok (b 0 0 0 1 1 1 \ c 0 0 0 0 0 0 1)),
   ("a rim rounded wider than its cylinder", filleted tall (fun p => p.z == 10) 6),
   -- Its corner fillets are bounded by planes that are not faces, and do not move with the walls.
   ("a rounded pocket with its walls moved and not its planes between", do
      let p := fun (x y : Rat) => ((Surd.ofRat x, Surd.ofRat y) : P2)
      let (start, legs) ← rounding [(p 10 10, 3), (p 40 10, 3), (p 40 30, 3), (p 10 30, 3)]
      (b 0 0 0 50 40 20 \ extrudePath start legs 5 20).edited fun s => match s with
        | .cyl c a _ => .ok (some (.cyl c a 16))
        | .plane n d =>
          let x := (d / (n.x + n.y + n.z)).abs
          if !n.z.isZero || x == 0 || x == 50 || (x == 40 && n.x.isZero) then .ok (some s)
          else .ok (some (.plane n ((if x == 10 then 9 else x + 1) * (n.x + n.y))))
        | _ => .ok (some s)),
   ("a block's edges all rounded wider than half of it", filleted (b 0 0 0 10 10 10) (fun _ => true) 6),
   ("a round of a radius below nothing", filleted (b 0 0 0 10 10 10) (fun _ => true) (-1)),
   ("an edge cut back past its face's other end", bevelled (b 0 0 0 4 10 10) (fun p => p.x == 0 && p.z == 10) (fun _ => false) (.two 6 6)),
   ("a solid that turns in, its edges all cut back", chamferAll (extrude [(0, 0), (20, 0), (20, 5), (5, 5), (5, 15), (0, 15)] 0 4) 1 false)]

/-- The errors the kernel gives for what it does not support yet. These are counted, and are not failures. -/
def known : List String := [
  "'s face with a crossing for an edge is not measured",
  "a cone's face with a crossing and more than one loop is not measured",
  "a crossing with no round cylinder in it is not measured",
  ", not of the second degree, is not measured",
  "a crossing that is not alike on two sides is not measured",
  "a crossing cut short at a corner that no roots say is not measured",
  "a crossing cut short on a bore through a ball's middle is not measured",
  "a loop is open"]  -- https://github.com/netrondev/leancad/issues/2

/-- `backToBack p q` is `true` when the two solids may touch back to back, that is, when a face of each lies on the
same surface, facing opposite ways. -/
def backToBack (p q : Solid) : Res Bool := do
  let (l, m) := (← (← Brep.make p).faces, ← (← Brep.make q).faces)
  return l.any fun f => m.any fun g => (f.surf.same g.surf).any fun turned => (f.out == g.out) == turned

def isZero (x : Iv) : Bool := x.hasZero && x.hi - x.lo < mkRat 1 (10 ^ 15)

/-- Solids whose edges are traced in floating point, scaled by `k`. -/
def followed (k : Rat) : List (String × Solid) :=
  let at_ := fun (x y z : Rat) => vec (Surd.ofRat (k * x)) (Surd.ofRat (k * y)) (Surd.ofRat (k * z))
  let long := fun (x : Rat) => Surd.ofRat (k * x)
  [("a ring less a bar", Solid.ring (at_ 0 0 0) (vec 0 0 1) (long 10) (long 3) \ Solid.cylinder (at_ 10 0 (-9)) (at_ 10 1 9) (long 2)),
   ("two skew bars", Solid.cylinder (at_ (-9) 0 0) (at_ 9 0 0) (long 3) ∪ Solid.cylinder (at_ 0 (1 / 2) (-9)) (at_ 0 (1 / 2) 9) (long 2)),
   ("half a ball less a skew bar", (Solid.ball (at_ 0 0 0) (long 5) \ Solid.cylinder (at_ 1 2 (-9)) (at_ 1 1 9) (long 2))
     \ Solid.block (at_ 0 (-9) (-9)) (at_ 9 9 0))]

/-- The numbers of edges, faces and vertices of a solid. -/
def counts (s : Solid) : Res (Nat × Nat × Nat) := do
  let b ← Brep.make s
  let f ← b.faces
  if !b.closed then throw "not closed"
  return (b.edges.length, f.length, (b.vertices f).length)

/-- A solid scaled down by a factor of a thousand million, or up by as much, is the same solid. -/
def sizeChecks : List (String × Bool) :=
  (followed 1).zipIdx.flatMap fun ((name, s), i) =>
    let same := (counts s).toOption
    [-9, -4, -1, 1, 2, 5, 9].map fun (e : Int) =>
      (s!"{name}, 10^{e} times as large", same.isSome && ((followed ((10 : Rat) ^ e))[i]?.bind fun (_, s) => (counts s).toOption) == same)

/-- Balls in a bore and in a cone, centred on the wall and beside it. No sum of other measures would catch a part that
is half a ball too large, so we check each between two bounds that do not use the boundary. -/
def borne : List (String × Solid) :=
  let bore := Solid.cylinder (vec 0 0 (-9)) (vec 0 0 9) 2
  let cone := fun (top wide : Surd) => Solid.frustum (vec 0 0 0) (vec 0 0 top) 0 wide
  [("a small ball on a bore's wall", bore ∩ ball (vec 2 0 0) 1), ("a ball on a bore's wall", bore ∩ ball (vec 2 0 0) 3),
   ("a large ball on a bore's wall", bore ∩ ball (vec 2 0 0) 5), ("a small ball on a cone's wall", cone 10 5 ∩ ball (vec 3 0 6) 1),
   ("a ball on a wide cone's wall", cone 30 60 ∩ ball (vec 10 0 5) 2), ("a ball on a narrow cone's wall", cone 30 3 ∩ ball (vec 1 0 10) 5),
   ("a ball in a cone", cone 10 5 ∩ ball (vec 1 0 6) 2), ("a ball about a cone's apex", cone 10 5 ∩ ball (vec (ratio 1 2) 0 1) 3),
   ("a ball through a cone and its base", cone 10 5 ∩ ball (vec 3 0 9) 2)]

/-- Prints a line immediately, even when output is not a terminal and would otherwise be buffered until the end. -/
def say (line : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn line
  out.flush

def main (args : List String) : IO UInt32 := do
  -- The STEP files go to `out/`, which git ignores, unless a directory is given.
  let dir := args.headD "out"
  -- This is how many random pairs of solids to test, 1000 unless given. CI passes fewer to keep the run short.
  let many := (args[1]?.bind String.toNat?).getD 1000
  let start ← IO.monoMsNow
  -- Each section's summary line shows the time since the previous one.
  let since ← IO.mkRef start
  let took : IO String := do
    let now ← IO.monoMsNow
    let ms := now - (← since.swap now)
    return s!", {ms / 1000}.{(ms % 1000) / 100} s"
  IO.FS.createDirAll dir
  let mut failed := 0
  for t in contacts do
    for merge in [true, false] do
      if let some why ← t.wrong dir merge then
        failed := failed + 1
        say s!"FAILED {t.name}, merge {merge}: {why}"
  say s!"{2 * contacts.length} unions of parts that touch{← took}"
  for (name, ok) in rootChecks ++ ivChecks do
    if !ok then
      failed := failed + 1
      say s!"FAILED: {name}"
  say s!"{rootChecks.length} checks of roots told exactly, {ivChecks.length} of enclosures{← took}"
  for (name, ok) in zeroChecks ++ surdChecks ++ sizeChecks do
    if !ok then
      failed := failed + 1
      say s!"FAILED {name}"
  say s!"{zeroChecks.length} checks of what is nothing, {surdChecks.length} of exact numbers, {sizeChecks.length} of sizes{← took}"
  for (name, s, want) in handChecks do
    let wrong := match s.bind report with
      | .ok r => if (r.volume - want).isZero then none else some s!"{r.volume}, not {want}"
      | .error why => some s!"refused: {why}"
    if let some why := wrong then
      failed := failed + 1
      say s!"FAILED {name}: {why}"
  for (name, s) in borne do
    let wrong := match s.report with
      | .ok r => if within s r.volume then none else some s!"{r.volume}, which it cannot have"
      | .error why => some s!"refused: {why}"
    if let some why := wrong then
      failed := failed + 1
      say s!"FAILED {name}: {why}"
  for (name, s) in refusals do
    if let .ok r := s.bind report then
      failed := failed + 1
      say s!"FAILED {name}: not refused, but {r.volume}"
  -- These are two skew bars, which the kernel does not measure. The value is the integral of what they share, computed
  -- by another program. Their union is more than the thicker bar, `162 π`, and less than both bars together, `234 π`.
  let bars := Solid.cylinder (vec (-9) 0 0) (vec 9 0 0) 3 ∪ Solid.cylinder (vec 0 (ratio 1 2) (-9)) (vec 0 (ratio 1 2) 9) 2
  match bars.volumeBetween 16 with
  | some (lo, hi) =>
    if !(lo ≤ 665.5147 && 665.5148 ≤ hi && lo > 162 * Iv.pi.hi && hi < 234 * Iv.pi.lo) then
      failed := failed + 1
      say s!"FAILED two skew bars are between {lo.floor} and {hi.ceil}"
  | none => failed := failed + 1; say "FAILED two skew bars are in no box"
  say s!"{handChecks.length} volumes worked out by hand, {refusals.length} refusals{← took}"
  -- Each case is printed as it finishes, with how long it took, so that slow ones stand out. We use as many workers as
  -- `LEAN_NUM_THREADS` gives, or as the machine has threads, with each case alone on one so that the time is its own.
  let cases := BrepBench.all
  let next ← IO.mkRef 0
  let bad ← IO.mkRef 0
  let threads := ((← IO.getEnv "LEAN_NUM_THREADS").bind String.toNat?).getD (System.Platform.Internal.getHardwareConcurrency ()).toNat
  let workers ← (List.range (max 1 threads)).mapM fun _ =>
    IO.asTask (prio := .dedicated) do
      repeat
        let i ← next.modifyGet fun i => (i, i + 1)
        let some c := cases[i]? | break
        let t ← IO.monoMsNow
        let why ← IO.lazyPure fun _ => wrong c
        let ms := (← IO.monoMsNow) - t
        match why with
        | some why => bad.modify (· + 1); say s!"FAILED {c.name}: {why}"
        | none => say s!"  {c.name} {ms / 1000}.{(ms % 1000) / 100} s"
  for w in workers do
    if let .error e := w.get then failed := failed + 1; say s!"FAILED {e}"
  failed := failed + (← bad.get)
  say s!"{cases.length} cases of brep-bench, by their formulas{← took}"
  -- A case file not listed in `BrepBench.lean` would otherwise be skipped silently.
  let files := (← System.FilePath.walkDir "BrepBench").filter fun f => f.extension == some "lean" && f.fileStem != some "util"
  if files.size != cases.length then
    failed := failed + 1
    say s!"FAILED {files.size} files of cases, but {cases.length} in BrepBench.lean"
  let mut state : UInt64 := 88172645463325252
  let mut held := 0
  let mut refused := 0
  let mut pairs := #[]
  for _ in [0:many] do
    let (((m, p), (n, q)), next) := (do return (← shape, ← shape) : StateM UInt64 _).run state
    state := next
    pairs := pairs.push (m, n, Task.spawn fun _ => (do
      let v := fun (s : Solid) => do
        let r ← s.report
        let some a := r.area | throw "no area"
        return (r.volume.enclose, a.enclose)
      let all := (← (p ∪ q).report).volume
      -- We check their intersection as well, since a part that is wrong in both alike would still add up.
      for (s, v) in [(p ∪ q, all), (p ∩ q, (← (p ∩ q).report).volume)] do
        if !(v.terms.isEmpty && s.extent.isNone) && !within s v then throw s!"a volume of {v}, which it cannot have"
      let (vp, ap) ← v p; let (vq, aq) ← v q; let (vu, au) ← v (p ∪ q); let (vi, ai) ← v (p ∩ q)
      -- Areas add up too, except where the solids touch. That area is in neither, so the sum comes out short by twice
      -- that.
      let skin := ap + aq - au - ai
      return isZero (vp + vq - vu - vi) && isZero ((← v (p \ q)).1 + vi - vp) &&
        (isZero skin || skin.lo > 0 && (← backToBack p q)) : Res Bool))
  for (m, n, sums) in pairs do
    match sums.get with
    | .ok true => held := held + 1
    | .ok false => failed := failed + 1; say s!"FAILED volumes or areas do not add up: {m}, {n}"
    | .error why =>
      if known.any fun k => (why.splitOn k).length > 1 then refused := refused + 1
      else failed := failed + 1; say s!"FAILED {m}, {n}: {why}"
  say s!"{many} pairs: volumes and areas add up for {held}, {refused} refused as known{← took}"
  say s!"{failed} failed"
  return if failed = 0 then 0 else 1
