/-
A solid written as STEP (AP214): exact surfaces and curves, their numbers as decimals.
-/
import LeanKernel.Ops
import LeanKernel.Fit
import Std.Data.HashMap
namespace LeanKernel.Step
open LeanKernel

structure State where
  lines : Array String := #[]
  points : List ((P3 × Nat) × Nat) := []
  /-- The places, ways and frames there are, by their text: none is written twice. -/
  known : Std.HashMap String Nat := {}

/-- The writer: a file so far, or the reason there is none. -/
abbrev W := StateT State (Except String)

/-- Where the first entity after the header's own is numbered from. -/
def first : Nat := 10

def put (text : String) : W Nat := fun s =>
  -- (The state is taken apart, so that the line is added to it and not to a copy.)
  match s with
  | ⟨lines, points, known⟩ =>
    if ["CART", "DIRE", "VECT", "AXIS"].contains (text.take 4).toString then
      match known[text]? with
      | some n => .ok (n, ⟨lines, points, known⟩)
      | none => let n := first + lines.size; .ok (n, ⟨lines.push text, points, known.insert text n⟩)
    else let n := lines.size; .ok (first + n, ⟨lines.push text, points, known⟩)

def real (x : Iv) : String :=
  -- (What is all but nothing is written by its own digits, not by its places after the point, which it may have none of.)
  let least := if x.lo < 0 then -x.hi else x.lo
  if least ≤ 0 || least * (10 ^ 9 : Nat) ≥ 1 then x.decimal 17 else
    let k := (toString (1 / least).ceil.toNat).length
    (Iv.mk (x.lo * (10 ^ k : Nat)) (x.hi * (10 ^ k : Nat))).decimal 17 ++ "E-" ++ toString k
def ref (n : Nat) : String := "#" ++ toString n
def refs (l : List Nat) : String := "(" ++ String.intercalate "," (l.map ref) ++ ")"
end LeanKernel.Step
/-! ### From floats -/
namespace LeanKernel.Net
open Step (W put ref refs)
open scoped FloatConst

/-- A number in decimals, to 10⁻¹³. -/
def dec (x : Float) : String :=
  let a := x.abs
  if a ≥ 1e5 || x.isNaN then Step.real (Iv.ofRat (floatRat x)) else
    let n := (a * 1e13).round.toUInt64.toNat
    let part := toString (n % 10000000000000)
    let part := if n % 10000000000000 = 0 then "" else (("".pushn '0' (13 - part.length) ++ part).dropEndWhile '0').toString
    (if x < 0 && n > 0 then "-" else "") ++ toString (n / 10000000000000) ++ "." ++ part

def triple (p : Pt) : String := "(" ++ dec p.x ++ "," ++ dec p.y ++ "," ++ dec p.z ++ ")"
def point (p : Pt) : W Nat := put ("CARTESIAN_POINT(''," ++ triple p ++ ")")

/-- How a ball's numbers are to lie: the way its poles are and, square to that, the one its turns are told from, in whole
numbers. Where those begin and end there is a seam from pole to pole, which readers draw where it is on the face: it is to be
well clear of the places the face's edges pass and of those between them and their middle. The first that is so, or else the
one most so; and where none is (as on a belt) the poles alone, where the numbers of one turn are without end. -/
def poles (o : Pt) (passed : Array Pt) : (Int × Int × Int) × (Int × Int × Int) :=
  let ways : List (Int × Int × Int) := [(0, 0, 1), (0, 1, 0), (1, 0, 0), (1, 2, 2), (2, -1, 2), (2, 2, -1), (-1, 2, 2)]
  let all := ways.flatMap fun ((x, y, z) : Int × Int × Int) =>
    ([(z, 0, -x), (-z, 0, x), (0, -z, y), (0, z, -y), (-y, x, 0), (y, -x, 0)] : List (Int × Int × Int)).filterMap fun w =>
      if w = (0, 0, 0) then none else some ((x, y, z), w)
  let one := fun ((x, y, z) : Int × Int × Int) => (⟨Float.ofInt x, Float.ofInt y, Float.ofInt z⟩ : Pt).unit
  let edges := passed.map fun p => (p - o).unit
  let m := (edges.foldl (· + ·) (⟨0, 0, 0⟩ : Pt)).smul (1 / max 1 edges.size.toFloat)
  let inner := if m.len < 0.1 then #[] else #[m.unit] ++ edges.map fun e => (e + m.unit).unit
  let seam := fun ((z, x) : (Int × Int × Int) × (Int × Int × Int)) =>
    let (z, x) := (one z, one x); let y := z.cross x
    (edges ++ inner).foldl (fun c e => min c (if e.dot x > 0 then (e.dot y).abs else (e.cross z).len)) (1 : Float)
  let ends := fun ((z, _) : (Int × Int × Int) × (Int × Int × Int)) => edges.foldl (fun c e => min c (e.cross (one z)).len) (1 : Float)
  let first := fun (clear : (Int × Int × Int) × (Int × Int × Int) → Float) (well : Float) =>
    (all.find? fun w => clear w > well).getD (all.foldl (fun b w => if clear w > clear b then w else b) ((0, 0, 1), (1, 0, 0)))
  let w := first seam 0.3
  if seam w > 0.05 then w else first ends 0.1

/-- A polynomial by its points of Bézier's, on from `a` to `b`, at as many numbers as its degree: each is gone in by in turn,
so that what comes out is the point of a spline that has those for its knots. -/
def blossom (l : Array Pt) (a b : Float) (at_ : Array Float) : Pt :=
  (at_.foldl (init := l) fun l t => (Array.range (l.size - 1)).map fun i => (l[i]!).mix l[i + 1]! ((t - a) / (b - a)))[0]!

/-- A polynomial by as many points as one of degree `d` has. -/
def raised (d : Nat) (p : Array Pt) : Array Pt :=
  (List.range (d + 1 - p.size)).foldl (init := p) fun (p : Array Pt) _ =>
    let m := p.size
    (Array.range (m + 1)).map fun i => if i = 0 then p[0]! else if i = m then p[m - 1]! else (p[i]!).mix p[i - 1]! (i.real / m.real)

/-- Polynomials each from where the last ends, as one spline, its numbers such that it goes on as fast as it came: with each
knot as few times as that can be. -/
def putChain (l : Array (Array Pt)) (tol : Float) : W Nat := do
  let n := l.size; let d := l.foldl (fun d p => max d (p.size - 1)) 1
  -- (All of the highest degree there is.)
  let l := l.map (raised d)
  -- (One may come to rest at its end, and then that says nothing.)
  let still := fun (p : Array Pt) (x : Float) => x < tol || x < 1e-4 * (p[d]! - p[0]!).len
  let mut ts := #[0.0, 1]
  for i in [1:n] do
    let a := ((l[i - 1]!)[d]! - (l[i - 1]!)[d - 1]!).len; let b := ((l[i]!)[1]! - (l[i]!)[0]!).len
    ts := ts.push (ts[i]! + (ts[i]! - ts[i - 1]!) * (if still l[i - 1]! a || still l[i]! b then 1 else b / a))
  let poles := fun (m : Nat) =>
    let knots := Array.replicate (d + 1) 0.0 ++ ((ts.extract 1 n).flatMap fun t => Array.replicate m t) ++ Array.replicate (d + 1) ts.back!
    (Array.range (knots.size - d - 1)).mapM fun i =>
      let of := (Array.range n).filterMap fun k => if ts[k]! < knots[i]! || ts[k + 1]! > knots[i + d + 1]! then none else
        some (blossom l[k]! ts[k]! ts[k + 1]! (knots.extract (i + 1) (i + d + 1)))
      if m = d || of.all fun q => (q - of[0]!).len < tol then some of[0]! else none
  let some (m, p) := ((List.range d).map (· + 1)).findSome? fun m => (poles m).map fun p => (m, p) | throw "a curve in parts that do not meet"
  put ("B_SPLINE_CURVE_WITH_KNOTS(''," ++ toString d ++ "," ++ refs (← p.mapM point).toList ++ ",.UNSPECIFIED.,.F.,.F.,(" ++
    String.intercalate "," ((List.range (n + 1)).map fun i => toString (if i = 0 || i = n then d + 1 else m)) ++ "),(" ++
    String.intercalate "," (ts.toList.map dec) ++ "),.UNSPECIFIED.)")
end LeanKernel.Net

namespace LeanKernel.Step
open LeanKernel

def triple (p : V3 Iv) : String := "(" ++ real p.x ++ "," ++ real p.y ++ "," ++ real p.z ++ ")"

def rootIv (x : Iv) : Iv := ⟨Iv.sqrtLo (max x.lo 0), Iv.sqrtHi x.hi⟩
/-- The root of an exact number from zero up, that one to twice the bits: a root has half of those it is told by. -/
def lengthIv (x : Surd) : Iv := rootIv (Iv.ofSurd x (2 * Iv.bits))
/-- One over a number above zero. -/
def overIv (x : Iv) : Iv := ⟨Iv.down x.hi⁻¹, Iv.up x.lo⁻¹⟩
def ivs (p : P3) : V3 Iv := V3.of p
def unit (p : P3) : V3 Iv := (ivs p).smul (overIv (lengthIv (p.dot p)))

def point (p : P3) : W Nat := put ("CARTESIAN_POINT(''," ++ triple (ivs p) ++ ")")
def direction (p : P3) : W Nat := do
  if p.isZero then throw "a direction of no length"
  put ("DIRECTION(''," ++ triple (unit p) ++ ")")

/-- Some direction square to another. -/
def across (a : P3) : P3 :=
  let x := a.cross (vec 1 0 0)
  let y := a.cross (vec 0 1 0)
  if (x.dot x - y.dot y).sign ≥ 0 then x else y

def frame (o z x : P3) : W Nat := do
  put ("AXIS2_PLACEMENT_3D(''," ++ ref (← point o) ++ "," ++ ref (← direction z) ++ "," ++ ref (← direction x) ++ ")")

/-- The same of enclosures. -/
def frameIv (o z x : V3 Iv) : W Nat := do
  let one := fun (v : V3 Iv) => put ("DIRECTION(''," ++ triple (v.smul (overIv (rootIv (v.dot v)))) ++ ")")
  let o ← put ("CARTESIAN_POINT(''," ++ triple o ++ ")")
  put ("AXIS2_PLACEMENT_3D(''," ++ ref o ++ "," ++ ref (← one z) ++ "," ++ ref (← one x) ++ ")")

/-- An ellipse about `c`, its half axes found from any two it goes round by. -/
def ellipse (c u w : P3) : W Nat := do
  let n := ivs (u.cross w)
  let write := fun (a b : V3 Iv) => do
    put ("ELLIPSE(''," ++ ref (← frameIv (ivs c) n a) ++ "," ++ real (rootIv (a.dot a)) ++ "," ++ real (rootIv (b.dot b)) ++ ")")
  let cross := u.dot w
  if cross.isZero then write (ivs u) (ivs w)
  else
    -- At half the angle of (u² - w², 2 u·w).
    let s := Iv.ofSurd (u.dot u - w.dot w)
    let t := Iv.ofSurd (2 * cross)
    let cos2 := s * overIv (rootIv (s * s + t * t))
    let half := Iv.ofRat (1 / 2)
    let co := rootIv (half * (Iv.ofRat 1 + cos2))
    let si := rootIv (half * (Iv.ofRat 1 - cos2))
    let si := if cross.sign < 0 then -si else si
    let (u, w) := (ivs u, ivs w)
    write (u.smul co + w.smul si) (w.smul co - u.smul si)

/-- The vertex at a place: the `k`th there, where faces that only touch have each their own. -/
def vertex (p : P3) (k : Nat := 0) : W Nat := do
  match (← get).points.find? (·.1 == (p, k)) with
  | some (_, n) => return n
  | none =>
    let n ← put ("VERTEX_POINT(''," ++ ref (← point p) ++ ")")
    modify fun s => { s with points := ((p, k), n) :: s.points }
    return n

def edge (g : Curve) (ends : Option (Curve.At × Curve.At)) (tips : Option (P3 × P3) := none)
    (which : Nat × Nat := (0, 0)) : W Nat := do
  let c ← match g with
    | .line p v => do
      let d ← put ("VECTOR(''," ++ ref (← direction v) ++ ",1.)")
      put ("LINE(''," ++ ref (← point p) ++ "," ++ ref d ++ ")")
    | .circle o a u _ r2 => do
      put ("CIRCLE(''," ++ ref (← frame o a u) ++ "," ++ real (lengthIv r2) ++ ")")
    | .ellipse c u w => ellipse c u w
    | .traced h => do
      let some (.t a, .t b) := ends | throw "an arc with no ends"
      let pt := fun (p : F3) => (⟨p.x, p.y, p.z⟩ : Net.Pt)
      let tip := fun (f : P3 × P3 → P3) (x : Curve.At) => pt (P3.float ((tips.map f).getD (g.point x)))
      let size := h.knots.foldl (fun m (p, _) => max m (pt (P3.float p) - pt (h.at_ 0).1).len) 0
      let l := Net.fit (fun a b t => some (pt (h.on a b t))) (size * 1e-11) (Surd.float a) (Surd.float b)
      Net.putChain (l.modify 0 (·.set! 0 (tip (·.1) (.t a))) |>.modify (l.size - 1) fun p => p.set! (p.size - 1) (tip (·.2) (.t b))) (size * 1e-11)
  let (a, b) := ends.getD (.turn 1 0, .turn 1 0)
  put ("EDGE_CURVE(''," ++ ref (← vertex ((tips.map (·.1)).getD (g.point a)) which.1) ++ "," ++
    ref (← vertex ((tips.map (·.2)).getD (g.point b)) which.2) ++ "," ++ ref c ++ ",.T.)")

def tf (b : Bool) : String := if b then ".T." else ".F."

def loop (edges : List (Nat × Bool)) : W Nat := do
  let l ← edges.mapM fun (e, fwd) => put ("ORIENTED_EDGE('',*,*," ++ ref e ++ "," ++ tf fwd ++ ")")
  put ("EDGE_LOOP(''," ++ refs l ++ ")")

/-- The arc tangent of a number above zero. -/
def atan (x : Iv) : Iv :=
  let one := fun (q : Rat) =>
    if q ≤ 1 then Iv.atan q else Iv.ofRat (1 / 2) * Iv.pi - Iv.atan q⁻¹
  ⟨(one x.lo).lo, (one x.hi).hi⟩

/-- A surface, and whether it is written facing inward. `at_` is a point of the face on it. -/
def surface (at_ : Option P3) (passed : Array Net.Pt) : Surf → W (Nat × Bool)
  | .quad c a p q s => do
    -- Its section: ρ² = p + q z + s z², `z` from `c` in true lengths.
    let a2 := a.dot a
    let up := overIv (lengthIv a2)
    let e := across a
    let turned := fun (curve : Nat) (inward : Bool) => do
      let axis ← put ("AXIS1_PLACEMENT(''," ++ ref (← point c) ++ "," ++ ref (← direction a) ++ ")")
      return (← put ("SURFACE_OF_REVOLUTION(''," ++ ref curve ++ "," ++ ref axis ++ ")"), inward)
    if s.isZero then
      let way := if q.sign < 0 then -a else a
      let f ← frame (c - a.smul (p / q)) (way.cross e) way
      turned (← put ("PARABOLA(''," ++ ref f ++ "," ++ real (Iv.ofSurd (q.abs / 4) * up) ++ ")")) (q.sign < 0)
    else
      let m := p - q * q / (4 * s)            -- ρ² in the middle
      let h := -(q / (2 * s))
      let o := c + a.smul h
      let size := fun (x : Surd) => real (lengthIv x)
      if s.sign < 0 then
        -- (Upright or lying, whichever is the longer, as it is written.)
        let f ← frame o (e.cross a) e
        turned (← put ("ELLIPSE(''," ++ ref f ++ "," ++ size m ++ "," ++ size (-(m / s) * a2) ++ ")")) false
      else if m.sign > 0 then
        let f ← frame o (e.cross a) e
        turned (← put ("HYPERBOLA(''," ++ ref f ++ "," ++ size m ++ "," ++ size (m / s * a2) ++ ")")) false
      else
        let below := match at_ with | some x => (a.dot (x - o)).sign < 0 | none => false
        let way := if below then -a else a
        let f ← frame o (way.cross e) way
        turned (← put ("HYPERBOLA(''," ++ ref f ++ "," ++ size (-(m / s) * a2) ++ "," ++ size (-m) ++ ")")) below
  | .tube c u w => do
    let d ← put ("VECTOR(''," ++ ref (← direction (u.cross w)) ++ ",1.)")
    return (← put ("SURFACE_OF_LINEAR_EXTRUSION(''," ++ ref (← ellipse c u w) ++ "," ++ ref d ++ ")"), false)
  | .egg c u v w => do
    -- The ball's net of nine by five, stretched.
    let h := root 2 * Surd.ofRat (1 / 2)
    let round : List (Surd × Surd × Surd) := [(1, 0, 1), (1, 1, h), (0, 1, 1), (-1, 1, h), (-1, 0, 1), (-1, -1, h), (0, -1, 1), (1, -1, h), (1, 0, 1)]
    let up : List (Surd × Surd × Surd) := [(0, -1, 1), (1, -1, h), (1, 0, 1), (1, 1, h), (0, 1, 1)]
    let net ← round.mapM fun (x, y, _) => do
      return refs (← up.mapM fun (r, z, _) => point (c + u.smul (x * r) + v.smul (y * r) + w.smul z))
    let weights := round.map fun (_, _, k) => "(" ++ String.intercalate "," (up.map fun (_, _, l) => real (Iv.ofSurd (k * l))) ++ ")"
    let rows := fun (l : List String) => "(" ++ String.intercalate "," l ++ ")"
    return (← put ("(BOUNDED_SURFACE()B_SPLINE_SURFACE(2,2," ++ rows net ++ ",.UNSPECIFIED.,.F.,.F.,.F.)" ++
      "B_SPLINE_SURFACE_WITH_KNOTS((3,2,2,2,3),(3,2,3),(0.,0.25,0.5,0.75,1.),(0.,0.5,1.),.UNSPECIFIED.)" ++
      "GEOMETRIC_REPRESENTATION_ITEM()RATIONAL_B_SPLINE_SURFACE(" ++ rows weights ++ ")REPRESENTATION_ITEM('')SURFACE())"),
      ((u.cross v).dot w).sign < 0)
  | .saddle c u v w => do
    let at_ := fun (x y : Surd) => point (c + u.smul x + v.smul y + w.smul (x * y))
    let net := [[← at_ (-1) (-1), ← at_ (-1) 1], [← at_ 1 (-1), ← at_ 1 1]]
    return (← put ("B_SPLINE_SURFACE_WITH_KNOTS('',1,1,(" ++ String.intercalate "," (net.map refs) ++
      "),.UNSPECIFIED.,.F.,.F.,.F.,(2,2),(2,2),(-1.,1.),(-1.,1.),.UNSPECIFIED.)"), ((u.cross v).dot w).sign < 0)
  -- (A lemon's own way, round by round, is in.)
  | s@(.torus _ _ R _) => do return (← plain s, R.sign < 0)
  | s => do return (← plain s, false)
where plain : Surf → W Nat
  | .plane n d => do
    put ("PLANE(''," ++ ref (← frame (n.smul (d / n.dot n)) n (across n)) ++ ")")
  | .sphere c r2 => do
    let o := P3.float c; let (z, x) := Net.poles ⟨o.x, o.y, o.z⟩ passed
    let way := fun ((x, y, z) : Int × Int × Int) => vec (Surd.ofRat x) (Surd.ofRat y) (Surd.ofRat z)
    put ("SPHERICAL_SURFACE(''," ++ ref (← frame c (way z) (way x)) ++ "," ++ real (lengthIv r2) ++ ")")
  | .cyl c a r2 => do
    put ("CYLINDRICAL_SURFACE(''," ++ ref (← frame c a (across a)) ++ "," ++ real (lengthIv r2) ++ ")")
  | .cone c a k2 => do
    -- (Placed where its face has an edge, and the axis's own length out from its apex only if that tells none: whoever reads it
    -- has some sixteen digits, and by an apex far off, or where it is all but flat, they would not tell where the face is.)
    let h := ((at_.map fun p => (p - c).dot a / a.dot a).filter fun h => h.sign > 0).getD 1
    put ("CONICAL_SURFACE(''," ++ ref (← frame (c + a.smul h) a (across a)) ++ "," ++
      real (lengthIv (k2 * a.dot a * (h * h))) ++ "," ++ real (atan (lengthIv k2)) ++ ")")
  | .torus c a R r => do
    let f ← frame c a (across a)
    let sizes := ref f ++ "," ++ real (Iv.ofSurd R.abs) ++ "," ++ real (Iv.ofSurd r)
    if (R - r).sign > 0 then put ("TOROIDAL_SURFACE(''," ++ sizes ++ ")")
    else put ("DEGENERATE_TOROIDAL_SURFACE(''," ++ sizes ++ "," ++ (if R.sign < 0 then ".F." else ".T.") ++ ")")
  | _ => throw "a surface not written"

/-- Whether a closed loop in the plane of normal `n` goes round a point of that plane: how
often a ray from the point crosses it, along the first of some ways that meets no corner. -/
def goesRound (n : P3) (l : List Coedge) (p : P3) : Res Bool := do
  let u := across n
  let w := n.cross u
  let ways : List (Rat × Rat) := [(1, 0), (0, 1), (3, 1), (1, 3), (-2, 5), (7, -3), (-5, -8), (11, 4)]
  let cast := fun (way : P3) => (do
    let m := n.cross way
    let wall := Surf.plane m (m.dot p)
    let hits ← l.mapM fun (e : Coedge) => (do
      match ← e.edge.curve.meets wall with
      | none => return none
      | some places =>
        let sides : List Curve.At := (e.edge.ends.map fun (a, b) => [a, b]).getD []
        -- (At a corner, or touching: another way is tried.)
        if sides.any fun a => (m.dot (e.edge.curve.point a - p)).isZero then return none
        if e.edge.curve.frame?.isSome && places.length = 1 then return none
        let inside := places.filter fun (a : Curve.At) => (way.dot (e.edge.curve.point a - p)).sign > 0 &&
          match e.edge.ends, a with
          | none, _ => true
          | some (.t x, .t y), .t z => ((z - x).sign * (z - y).sign) < 0
          | some (.turn x y, .turn x' y'), .turn x'' y'' =>
            turnLt (turnFrom (x, y) (x'', y'')) (turnFrom (x, y) (x', y'))
          | _, _ => false
        return some inside.length : Res (Option Nat))
    return (hits.mapM id).map fun (l : List Nat) => l.foldl (· + ·) 0 : Res (Option Nat))
  let found := ways.findSome? fun (x, y) =>
    match cast (u.smul (Surd.ofRat x) + w.smul (Surd.ofRat y)) with
    | .ok (some k) => some (k % 2 = 1)
    | _ => none
  match found with
  | some b => return b
  | none => throw "which part of a plane a hole is in is not told"

/-- Points along an edge as its face goes, to its end but not with it. -/
def trail (c : Coedge) : List F3 :=
  let l : List F3 := match c.edge.curve, c.edge.ends with
    | .traced g, some (.t a, .t b) => (g.part (Surd.float a) (Surd.float b)).map (·.1)
    | .line p v, some (.t a, .t b) =>
      let (a, b) := (Surd.float a, Surd.float b)
      (List.range 33).map fun i => P3.float p + (P3.float v).smul (a + (b - a) * i.toFloat / 32)
    | g, ends => match g.frame? with
      | some (o, u, w) =>
        let angle := fun | Curve.At.turn x y => Float.atan2 (Surd.float y) (Surd.float x) | _ => 0
        let (a, b) := match ends with
          | some (a, b) => let a := angle a; let b := angle b; (a, if b > a then b else b + tau)
          | none => (0, tau)
        (List.range 97).map fun i =>
          let t := a + (b - a) * i.toFloat / 96
          P3.float o + (P3.float u).smul t.cos + (P3.float w).smul t.sin
      | none => []
  (if c.fwd then l else l.reverse).dropLast

/-- Twice the area a closed row of points in the plane goes round, counter-clockwise. -/
def areaF (l : List (Float × Float)) : Float :=
  (l.zip (l.drop 1 ++ l.take 1)).foldl (fun acc (a, b) => acc + (a.1 * b.2 - a.2 * b.1)) 0

/-- How often it goes round a point. -/
def woundF (l : List (Float × Float)) (p : Float × Float) : Float :=
  let t := (l.zip (l.drop 1 ++ l.take 1)).foldl (init := (0 : Float)) fun acc (a, b) =>
    let (x, y) := (a.1 - p.1, a.2 - p.2); let (z, w) := (b.1 - p.1, b.2 - p.2)
    acc + Float.atan2 (x * w - y * z) (x * z + y * w)
  (t / tau).round

/-- A face's loops by the parts they bound: two are of one part where every loop has both on the
same side of it. The surface is laid on a plane for it, a ball by a view from the point asked
after, a tube with its one end at the plane's middle. -/
def partsNear (f : Face) : Res (List (List (List Coedge))) := do
  if f.loops.length ≤ 1 then return [f.loops]
  let trails := f.loops.map fun l => l.flatMap trail
  let mid := fun (l : List Coedge) => match l with
    | c :: _ => let t := trail c; t.getD (t.length / 2) ⟨0, 0, 0⟩
    | [] => ⟨0, 0, 0⟩
  let turned := fun (x : Float) => if f.out then x else -x
  -- Whether a point is to a loop's left.
  let left : Option (List F3 → F3 → Bool) := match f.surf with
    | .plane n _ =>
      let (e, g) := frameF (F3.unit (P3.float n))
      let flat := fun (p : F3) => (p.dot e, p.dot g)
      some fun l p => let l := l.map flat
        if turned (areaF l) > 0 then woundF l (flat p) != 0 else woundF l (flat p) == 0
    | .sphere c _ => some fun l p =>
        -- (Seen from `p` on the far side's plane, `p` itself is everywhere out.)
        let o := P3.float c
        let a := F3.unit (p - o); let (e, g) := frameF a
        let r := F3.len (p - o)
        let flat := fun (q : F3) => let w := q - o; let k := 1 / (r - w.dot a + 1e-300); (k * w.dot e, k * w.dot g)
        -- (The far side is seen from within the ball, so the other way round.)
        turned (areaF (l.map flat)) > 0
    | .cyl c a _ | .cone c a _ | .quad c a .. | .tube c a _ =>
      let a := match f.surf with | .tube _ u w => u.cross w | _ => a
      let a := F3.unit (P3.float a); let o := P3.float c; let (e, g) := frameF a
      let all := trails.flatten.map fun p => (p - o).dot a
      let lo := all.foldl min 1e300; let hi := all.foldl max (-1e300)
      let flat := fun (q : F3) =>
        let w := q - o
        -- (Upside down, so that it is seen from out of the tube.)
        let k := (-(w.dot a - lo) / (hi - lo + 1e-300)).exp
        let t := Float.atan2 (w.dot g) (w.dot e)
        (k * t.cos, k * t.sin)
      some fun l p => let l := l.map flat
        if turned (areaF l) > 0 then woundF l (flat p) != 0 else woundF l (flat p) == 0
    | .egg c u v w => some fun l p =>
        -- (As a ball's, drawn in again to one.)
        let o := P3.float c; let (u, v, w) := (P3.float u, P3.float v, P3.float w)
        let back := fun (q : F3) => let d := q - o; (⟨d.dot u / u.dot u, d.dot v / v.dot v, d.dot w / w.dot w⟩ : F3)
        let a := F3.unit (back p); let (e, g) := frameF a
        let flat := fun (q : F3) => let d := back q; let k := 1 / (1 - d.dot a + 1e-300); (k * d.dot e, k * d.dot g)
        (turned (areaF (l.map flat)) > 0) == ((u.cross v).dot w > 0)
    | .saddle _ u v w =>
      let (u, v, w) := (P3.float u, P3.float v, P3.float w)
      let flat := fun (p : F3) => (p.dot u, p.dot v * (if (u.cross v).dot w > 0 then 1 else -1))
      some fun l p => let l := l.map flat
        if turned (areaF l) > 0 then woundF l (flat p) != 0 else woundF l (flat p) == 0
    | .torus .. => none
  match left with
  | none => return [f.loops]
  | some left =>
    let keys := f.loops.zipIdx.map fun (l, i) => (trails.zipIdx.map fun (t, k) => i = k || left t (mid l), l)
    return keys.foldl (init := ([] : List (List Bool × List (List Coedge)))) (fun acc (k, l) =>
      if acc.any (·.1 = k) then acc.map fun (k', ls) => if k' = k then (k', ls ++ [l]) else (k', ls) else acc ++ [(k, [l])])
      |>.map (·.2)

/-- A face's loops, a list to each connected part of it. -/
def partsOf (f : Face) : Res (List (List (List Coedge))) := do
  let m ← match f.exact with
    | .ok m => pure m
    | .error _ => return ← partsNear f
  if m.parts = 1 then return [f.loops]
  if m.parts = f.loops.length then return f.loops.map ([·])
  match f.surf with
  | .plane n _ =>
    let sized ← f.loops.mapM fun l => do
      let v ← l.mapM Coedge.moment
      let area := fun (v : V3 Val) => Face.signed f.out (v.dot (V3.of n))
      return (l, (Val.sum (v.map area)).enclose)
    let outer := sized.filter (·.2.lo > 0)
    let holes := sized.filter (·.2.lo ≤ 0)
    -- A hole is the least outer loop's that goes round it.
    let homes ← holes.mapM fun (h, _) => do
      let some p := h.head?.map fun e => e.edge.curve.point ((e.edge.ends.map (·.1)).getD (.turn 1 0)) | throw "a hole of no edges"
      let round ← outer.zipIdx.filterM fun ((o, _), _) => goesRound n o p
      match sortBy (fun a b => a.1.2.lo < b.1.2.lo) round with
      | (_, k) :: _ => return (k, h)
      | [] => throw "a hole in no part of its plane"
    return outer.zipIdx.map fun ((o, _), k) => o :: (homes.filter (·.1 = k)).map (·.2)
  | .torus .. =>
    return (← f.ringSpans).map fun s => (s.first.toList ++ s.last.toList).map ([·])
  | .cyl c a _ | .cone c a _ | .quad c a .. =>
    -- Bands, by twos along the axis.
    let round := f.loops.filter fun l => !((Val.sum (l.map (Face.turnAbout a))).terms.isEmpty)
    if round.length < f.loops.length then throw "which of a tube's bands a hole is in is not told"
    -- (Each at its mean height, its turn about the axis told with it.)
    let height := fun (l : List Coedge) =>
      let v := (Val.sum (l.map (Face.heightTurn c a 1))).enclose
      let t := (Val.sum (l.map (Face.turnAbout a))).enclose
      if t.lo > 0 then v else -v
    let l := sortBy (fun x y => (height x).hi < (height y).lo) round
    if l.length < round.length then throw "two rims of a tube at one height"
    return Brep.byTwos l
  | _ => throw s!"which part of a {f.surf.kind} a hole is in is not told"

/-- A whole ball's or ring's bounds: an edge along its seams. -/
def seams : Surf → W (List (Nat × Bool))
  | .egg c u _ w => do
    let e ← edge (Curve.ellipse c u w) (some (.turn 0 (-1), .turn 0 1))
    return [(e, true), (e, false)]
  | .sphere c r2 => do
    let r ← rootOf "a ball's radius" r2
    let g := Curve.circle c (vec 0 (-1) 0) (vec r 0 0) (vec 0 0 r) r2
    let e ← edge g (some (.turn 0 (-1), .turn 0 1))
    return [(e, true), (e, false)]
  | .quad c a p q s => do
    if s.sign ≥ 0 then throw "a whole surface without end"
    let m := p - q * q / (4 * s)
    let o := c + a.smul (-(q / (2 * s)))
    let .circle _ _ u _ _ ← Curve.mkCircle o a m | throw "no circle"
    let g := Curve.ellipse o u (a.smul (← rootOf "a spheroid's length" (-(m / s))))
    let e ← edge g (some (.turn 0 (-1), .turn 0 1))
    return [(e, true), (e, false)]
  | .torus c a R r => do
    if (R - r).sign ≤ 0 then
      -- An apple or a lemon: one seam up its outside, from the axis to the axis.
      let .circle _ _ u _ _ ← Curve.mkCircle c a 1 | throw "no circle"
      let w := a.smul (r / (← rootOf "a torus's axis" (a.dot a)))
      let co := -(R / r)
      let si ← rootOf "where a torus meets its axis" (1 - co * co)
      let g := Curve.circle (c + u.smul R) (u.cross a) (u.smul r) w (r * r)
      let g := if si.isZero then Curve.circle (c + u.smul R) (u.cross a) (u.smul (-r)) (-w) (r * r) else g
      let e ← edge g (if si.isZero then none else some (.turn co (-si), .turn co si))
      return [(e, true), (e, false)]
    let .circle _ _ u _ _ ← Curve.mkCircle c a ((R + r) * (R + r)) | throw "no circle"
    let len ← rootOf "a torus's axis" (a.dot a)
    let outer := Curve.circle c a u ((a.cross u).smul len.inv) ((R + r) * (R + r))
    -- (Round the tube where the outer circle starts, up its outside.)
    let tube := Curve.circle (c + u.smul (R / (R + r))) (u.cross a) (u.smul (r / (R + r))) (a.smul (r / len)) (r * r)
    let e ← edge outer none
    let t ← edge tube none
    return [(e, true), (t, true), (e, false), (t, false)]
  | _ => throw "a whole surface without end"

/-- The seam of a horn's face from its one circle to the point the horn comes to: which of the
two turns from the circle to there the face takes is told by nothing else, as both end at it. -/
def hornSeam (f : Face) (loops : List (List Coedge)) : W (List (Nat × Bool)) := do
  let .torus c a R r := f.surf | return []
  if R ≠ r || loops.length ≠ 1 then return []
  if loops.flatten.any (·.edge.ends.isSome) then return []
  let [span] ← ({ f with loops := loops } : Face).ringSpans | return []
  let some e := span.first.or span.last | return []
  let up := span.first.isSome
  let p := e.edge.curve.point (.turn 1 0)
  let h := a.dot (p - c) / a.dot a
  let w := p - c - a.smul h
  let dir := w.smul (← rootOf "a horn's circle" (w.dot w)).inv
  let k := a.smul (← rootOf "a torus's axis" (a.dot a)).inv
  let m := c + dir.smul R
  let (x, y) := if up then span.start else span.stop
  let u := p - m
  let on := (k.smul x - dir.smul y).smul r
  let on := if up then on else -on
  let (co, si) := turnFrom span.start span.stop
  let g := Curve.circle m (u.cross on) u on (r * r)
  let n ← edge g (some (.turn 1 0, .turn co si))
  return [(n, true), (n, false)]

structure Made where
  entity : Nat
  edges : List Nat
  /-- A third of the integral of `x · n` over it, where it is known. -/
  volume : Option Val
  box : Option Box

def boxOf (l : List Box) : Option Box := match l with | b :: rest => some (rest.foldl Box.join b) | [] => none

def body (b : Brep) : W (List Nat) := do
  let faces ← b.faces
  let corners := b.vertices faces
  let edges ← b.edges.zipIdx.mapM fun (e, i) => do
    let which := fun (j : Nat) => match corners.find? (·.2.contains j) with
      | some (p, _) => (corners.filter (·.1 == p)).findIdx (·.2.contains j)
      | none => 0
    edge e.curve e.ends e.tips (which (2 * i), which (2 * i + 1))
  let number := fun (c : Coedge) => (c.number b).bind (edges[·]?)
  let mut made : List Made := []
  for f in faces do
    let groups ← if f.loops.isEmpty then pure [[]] else partsOf f
    for loops in groups do
      let mut own : List Nat := []
      let mut bounds : List Nat := []
      if loops.isEmpty then
        let l ← seams f.surf
        own := l.map (·.1)
        bounds := [← put ("FACE_OUTER_BOUND(''," ++ ref (← loop l) ++ ",.T.)")]
      for l in loops do
        let l' ← l.mapM fun c => do
          let some n := number c | throw "an edge not written"
          return (n, c.fwd)
        let l' := l' ++ (← hornSeam f loops)
        own := own ++ l'.map (·.1)
        bounds := bounds ++ [← put ((if bounds.isEmpty && loops.length = 1 then "FACE_OUTER_BOUND(''," else "FACE_BOUND(''," ) ++
          ref (← loop l') ++ ",.T.)")]
      let some_ := loops.flatten.findSome? fun e =>
        (e.ends.map (·.1)).or (e.edge.curve.frame?.map fun (c, u, _) => c + u)
      let (s, inward) ← surface some_ ((f.loops.flatten.flatMap trail).toArray.map fun p => ⟨p.x, p.y, p.z⟩) f.surf
      let n ← put ("ADVANCED_FACE(''," ++ refs bounds ++ "," ++ ref s ++ "," ++ tf (f.out != inward) ++ ")")
      let third := (({ f with loops := loops } : Face).measure.toOption).map fun (m, _) =>
        Val.ofSurd (Surd.ofRat (1 / 3)) * ((V3.of m.centre).dot m.vector + m.about)
      let box := match f.surf, loops with
        | .sphere c r2, _ => some ((Box.point c).grow (Iv.sqrtHi (Iv.ofSurd r2).hi))
        | .torus c _ R r, _ => some ((Box.point c).grow (up (R.abs + r)))
        | .quad c a p q s, [] =>
          let m := p - q * q / (4 * s)
          some ((Box.point (c + a.smul (-(q / (2 * s))))).grow (Iv.sqrtHi (Iv.ofSurd (m - m / s * a.dot a)).hi))
        | _, _ => boxOf (loops.flatten.filterMap fun e => match e.ends with
          | some (p, q) => some ((Box.point p).join (Box.point q))
          | none => e.edge.curve.box?)
      made := ⟨n, own, third, box⟩ :: made
  let groups := shells made.length (made.map fun m => (m.entity, m.edges))
  let found ← groups.mapM fun g => do
    let own := made.filter fun m => g.contains m.entity
    let n ← put ("CLOSED_SHELL(''," ++ refs g ++ ")")
    return (n, (own.mapM fun (m : Made) => m.volume).map fun l => (Val.sum l).enclose, boxOf (own.filterMap (·.box)))
  let holds := fun (a b : Option Box) => match a, b with
    | some a, some b => a.lo.1 ≤ b.lo.1 && a.lo.2.1 ≤ b.lo.2.1 && a.lo.2.2 ≤ b.lo.2.2 &&
        b.hi.1 ≤ a.hi.1 && b.hi.2.1 ≤ a.hi.2.1 && b.hi.2.2 ≤ a.hi.2.2
    | _, _ => false
  -- A shell looks inward where its volume is below zero. Where that is not known it must be
  -- plain: alone, or held by no other's box.
  let found ← found.mapM fun (n, v, box) => do
    match v with
    | some v => return (n, v, box)
    | none =>
      if found.any fun (m, _, b) => m ≠ n && holds b box then throw "a shell within another, of no known volume"
      return (n, Iv.ofRat (10 ^ 30 : Nat), box)
  let outer := found.filter fun s => s.2.1.lo > 0
  let hollow := found.filter fun s => s.2.1.lo ≤ 0
  -- A hollow is the least solid's that is larger than it and whose box holds its own.
  let homes ← hollow.mapM fun h => do
    let fit := sortBy (fun a b => a.2.1.lo < b.2.1.lo) (outer.filter fun o => o.2.1.lo > -h.2.1.lo && holds o.2.2 h.2.2)
    match fit with
    | o :: _ => return (o.1, h.1)
    | [] => throw "a hollow in no solid"
  outer.mapM fun o => do
    match (homes.filter (·.1 = o.1)).map (·.2) with
    | [] => put ("MANIFOLD_SOLID_BREP(''," ++ ref o.1 ++ ")")
    | voids =>
      let l ← voids.mapM fun v => put ("ORIENTED_CLOSED_SHELL('',*," ++ ref v ++ ",.T.)")
      put ("BREP_WITH_VOIDS(''," ++ ref o.1 ++ "," ++ refs l ++ ")")

/-- A file about what is written. -/
def wrap (name : String) (body : W (List Nat)) : Res String := do
  let all : W Unit := do
    let solids ← body
    let axes ← frame (vec 0 0 0) (vec 0 0 1) (vec 1 0 0)
    let rep ← put ("ADVANCED_BREP_SHAPE_REPRESENTATION('" ++ name ++ "'," ++ refs (axes :: solids) ++ ",#9)")
    let product ← put ("PRODUCT('" ++ name ++ "','" ++ name ++ "','',(#3))")
    let _ ← put ("PRODUCT_RELATED_PRODUCT_CATEGORY('part',$,(" ++ ref product ++ "))")
    let formed ← put ("PRODUCT_DEFINITION_FORMATION('',''," ++ ref product ++ ")")
    let defined ← put ("PRODUCT_DEFINITION('design',''," ++ ref formed ++ ",#4)")
    let shape ← put ("PRODUCT_DEFINITION_SHAPE('',''," ++ ref defined ++ ")")
    let _ ← put ("SHAPE_DEFINITION_REPRESENTATION(" ++ ref shape ++ "," ++ ref rep ++ ")")
  let (_, s) ← all.run {}
  let head := "ISO-10303-21;\nHEADER;\nFILE_DESCRIPTION((''),'2;1');\nFILE_NAME('" ++ name ++
    "','',(''),(''),'leancad','leancad','');\n" ++
    "FILE_SCHEMA(('AUTOMOTIVE_DESIGN { 1 0 10303 214 1 1 1 1 }'));\nENDSEC;\nDATA;\n" ++
    "#1=APPLICATION_CONTEXT('core data for automotive mechanical design processes');\n" ++
    "#2=APPLICATION_PROTOCOL_DEFINITION('international standard','automotive_design',2000,#1);\n" ++
    "#3=PRODUCT_CONTEXT('',#1,'mechanical');\n#4=PRODUCT_DEFINITION_CONTEXT('part definition',#1,'design');\n" ++
    "#5=(LENGTH_UNIT() NAMED_UNIT(*) SI_UNIT(.MILLI.,.METRE.));\n" ++
    "#6=(NAMED_UNIT(*) PLANE_ANGLE_UNIT() SI_UNIT($,.RADIAN.));\n" ++
    "#7=(NAMED_UNIT(*) SI_UNIT($,.STERADIAN.) SOLID_ANGLE_UNIT());\n" ++
    "#8=UNCERTAINTY_MEASURE_WITH_UNIT(LENGTH_MEASURE(1.E-7),#5,'distance_accuracy_value','confusion accuracy');\n" ++
    "#9=(GEOMETRIC_REPRESENTATION_CONTEXT(3) GLOBAL_UNCERTAINTY_ASSIGNED_CONTEXT((#8)) GLOBAL_UNIT_ASSIGNED_CONTEXT((#5,#6,#7)) REPRESENTATION_CONTEXT('','3D'));\n"
  let data := s.lines.toList.zipIdx.map fun (l, i) => ref (first + i) ++ "=" ++ l ++ ";\n"
  return head ++ String.join data ++ "ENDSEC;\nEND-ISO-10303-21;\n"

/-- Bodies in one file: none shares an edge or a vertex with another. -/
def file (name : String) (l : List Brep) : Res String := do
  if l.any (!·.closed) then throw "an edge without a face on each side"
  if l.all fun b => b.edges.isEmpty && b.whole.isEmpty then throw "nothing is left of it"
  wrap name do return (← l.mapM fun b => do modify ({ · with points := [] }); body b).flatten

end LeanKernel.Step

/-- Solids as a STEP file, each a body of its own: as `Solid.unite` leaves them. -/
def LeanKernel.Solid.steps (l : List LeanKernel.Solid) (name : String) : LeanKernel.Res String := do
  LeanKernel.Step.file name (← l.mapM (·.boundary))

/-- A recipe's solid as a STEP file. -/
def LeanKernel.Solid.step (s : LeanKernel.Solid) (name : String) : LeanKernel.Res String := steps [s] name
