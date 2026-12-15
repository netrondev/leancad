/-
The solid a rigid body passes through under any motion.

Under a screw the body sees the same motion at every moment. Under another it does not, so where a
face touches what is swept is no one curve: it is a surface in three numbers, two of the face and
the time, where the face's normal is square to the way it goes there. That surface is found by
which corners of a coarse net of boxes over the three numbers it is on either side of, and covered
by four-sided parts: a place on it in each box it passes, a part about each side of a box it cuts.
Two parts side by side have one border, the same from both, and a box against an end of the numbers
is taken as flat, so that the parts end where the face does. Each place of a part is put on the
surface itself. The net decides only how it is divided.

The edges that stand out draw sheets too, whole: what is more than needed of one is within the
solid, and is cut off along the borders of the faces' parts.
-/
import LeanKernel.Touch
import LeanKernel.Blend
namespace LeanKernel.Net
open scoped FloatConst

/-- A motion by a number from 0 to 1, smooth a little past both: where a point of the body is, and
which point of the body is somewhere. -/
structure Motion where
  move : Float → Pt → Pt
  back : Float → Pt → Pt

namespace Motion
/-- How a point of the body goes. -/
def way (m : Motion) (t : Float) (p : Pt) : Pt :=
  let h := 1e-3
  ((m.move (t + h) p - m.move (t - h) p).smul 8 - (m.move (t + 2 * h) p - m.move (t - 2 * h) p)).smul (1 / (12 * h))
/-- The same in the body's own directions then. -/
def own (m : Motion) (t : Float) (p : Pt) : Pt :=
  let h := 1e-3
  let at_ := fun (s : Float) => m.back t (m.move (t + s) p)
  ((at_ h - at_ (-h)).smul 8 - (at_ (2 * h) - at_ (-2 * h))).smul (1 / (12 * h))
def slide (d : Pt) : Motion := ⟨fun t p => p + d.smul t, fun t p => p - d.smul t⟩
/-- A frame carried along, with the body in the frame's own numbers. -/
def riding (f : Float → Frame) : Motion := ⟨fun t => (f t).put, fun t => (f t).back⟩
def turn (o z : Pt) (a : Float) (p : Pt) : Pt :=
  let d := p - o; let h := d.dot z; let w := d - z.smul h
  o + z.smul h + w.smul a.cos + (z.cross w).smul a.sin
/-- One and then the other, at the same time. -/
def andThen (a b : Motion) : Motion := ⟨fun t p => b.move t (a.move t p), fun t p => a.back t (b.back t p)⟩
def turning (o z : Pt) (a b : Float) : Motion :=
  ⟨fun t => turn o z (a + (b - a) * t), fun t => turn o z (-(a + (b - a) * t))⟩
def part (m : Motion) (a b : Float) : Motion := ⟨fun t => m.move (a + (b - a) * t), fun t => m.back (a + (b - a) * t)⟩
/-- How a rigid body goes at `t`, in its own directions: `(w, a)`, by which a point `q` of it goes `w + a × q`. (Its own way
is `back` of the rate of `move`, so of the turn `R` and the slide `c` it is `Rᵀ(R' q + c')`, and `RᵀR'` turns about `a`.) -/
def twist (m : Motion) (t : Float) : Pt × Pt :=
  let w := m.own t ⟨0, 0, 0⟩
  let x := m.own t ⟨1, 0, 0⟩ - w; let y := m.own t ⟨0, 1, 0⟩ - w; let z := m.own t ⟨0, 0, 1⟩ - w
  (w, ⟨(y.z - z.y) / 2, (z.x - x.z) / 2, (x.y - y.x) / 2⟩)
/-- The same at all times, worked out once from a little before 0 to a little after 1: if the body goes so, at places
`spots` as far apart as `size`, at most so fast as `rate`. Else none, as a motion that is not rigid has no such. -/
def twists (m : Motion) (spots : Array Pt) (size rate : Float) : Option (Float → Pt × Pt) :=
  let past := 1 / 16
  let l := tabledAll (fun s => let (w, a) := m.twist ((1 + 2 * past) * s - past); #[w, a]) #[rate * 1e-13, rate / size * 1e-13]
  -- (Further off than that, as it is.)
  let f := fun (t : Float) => let s := (t + past) / (1 + 2 * past)
    if s < 0 || s > 1 then m.twist t else ((l[0]!).at_ s, (l[1]!).at_ s)
  let rigid := (Array.range 13).all fun i => let t := (i.real + 0.37) / 13 * (1 + 2 * past) - past; let (w, a) := f t
    spots.all fun p => (m.own t p - (w + a.cross p)).len < rate * 1e-9
  if rigid then some f else none
end Motion

/-! ### A surface in three numbers -/

private def Pt.set (p : Pt) (i : Nat) (x : Float) : Pt :=
  if i = 0 then { p with x } else if i = 1 then { p with y := x } else { p with z := x }

/-- The place of a function's zero from one, along `d`. -/
def onto0 (g : Pt → Float) (p d : Pt) : Pt := Id.run do
  let mut x := 0.0
  let h := 1e-5
  for _ in [0:12] do
    let q := p + d.smul x
    let y := g q
    let r := (g (q + d.smul h) - g (q - d.smul h)) / (2 * h)
    let e := y / r
    if !e.isFinite then return p
    x := x - max (-0.1) (min 0.1 e)
    if e.abs < 1e-12 then break
  return p + d.smul x

/-- The same along the third number alone, by what the function is along it from the first two. -/
def onto0t (f : Float → Float) (p : Pt) : Pt := Id.run do
  let mut x := 0.0
  let h := 1e-5
  for _ in [0:12] do
    let y := f (p.z + x)
    let r := (f (p.z + x + h) - f (p.z + x - h)) / (2 * h)
    let e := y / r
    if !e.isFinite then return p
    x := x - max (-0.1) (min 0.1 e)
    if e.abs < 1e-12 then break
  return { p with z := p.z + x }

/-- The parts of the surface in the unit cube where a function is zero, by a net of so many boxes
each way: each a place in the cube by two numbers, its four borders shared with those beside it. (`along` is the same
function by the first two numbers and then the third, which may be quicker along that: a place is put on the surface along
the third alone where the way to it is near that, as it is but where the surface turns back along it.) -/
def level3 (g : Pt → Float) (n0 n1 n2 : Nat) (along : Float → Float → Float → Float := fun u v t => g ⟨u, v, t⟩) :
    Array (Float → Float → Pt) := Id.run do
  let onto := fun (p d : Pt) => if d.z.abs > 0.9 then onto0t (along p.x p.y) p else onto0 g p d
  let ns := #[n0, n1, n2]
  let place := ns.mapIdx fun d n => (Array.range (n + 1)).map fun i =>
    if i = 0 then 0.0 else if i ≥ n then 1.0 else (i.real + 0.1237 * (1 + (i.real * 1.7 + d.real).sin)) / n.real
  let at_ := fun (i j k : Nat) => (⟨(place[0]!)[i]!, (place[1]!)[j]!, (place[2]!)[k]!⟩ : Pt)
  let num := fun (i j k : Nat) => (i * (n1 + 1) + j) * (n2 + 1) + k
  let mut up : Array Bool := Array.mkEmpty ((n0 + 1) * (n1 + 1) * (n2 + 1))
  for i in [0:n0 + 1] do for j in [0:n1 + 1] do for k in [0:n2 + 1] do up := up.push (g (at_ i j k) ≥ 0)
  let look := fun (i : Array Nat) => up[num i[0]! i[1]! i[2]!]!
  let spot := fun (i : Array Nat) => at_ i[0]! i[1]! i[2]!
  let grad := fun (p : Pt) => let h := 1e-5
    (⟨g (p + ⟨h, 0, 0⟩) - g (p - ⟨h, 0, 0⟩), g (p + ⟨0, h, 0⟩) - g (p - ⟨0, h, 0⟩), g (p + ⟨0, 0, h⟩) - g (p - ⟨0, 0, h⟩)⟩ : Pt).smul (0.5 / h)
  -- The boxes, with a flat one at each end: number c is from place c - 1 to place c.
  let w1 := n1 + 2; let w2 := n2 + 2
  let box := fun (c : Array Nat) => (c[0]! * w1 + c[1]!) * w2 + c[2]!
  -- Of each box its twelve sides by the one part of the surface they are on, and a place on that.
  let mut parts : Array (Array Nat) := Array.replicate ((n0 + 2) * w1 * w2) #[]
  let mut spots : Array Pt := #[]
  for c0 in [0:n0 + 2] do for c1 in [0:w1] do for c2 in [0:w2] do
    let c := #[c0, c1, c2]
    let lo := c.map (· - 1); let hi := (Array.range 3).map fun d => min c[d]! ns[d]!
    let corner := fun (d : Nat) (a b s : Nat) =>
      let i := lo
      let i := if s = 1 then i.set! d hi[d]! else i
      let i := if a = 1 then i.set! ((d + 1) % 3) hi[(d + 1) % 3]! else i
      if b = 1 then i.set! ((d + 2) % 3) hi[(d + 2) % 3]! else i
    let cut := (Array.range 12).map fun e =>
      let d := e / 4; let a := e % 2; let b := e / 2 % 2
      look (corner d a b 0) != look (corner d a b 1)
    if !cut.any id then continue
    let mut group := Array.range 12
    let mut links : Array (Nat × Nat) := #[]
    -- Each flat side: square to `d`, at either end of it.
    for d in [0:3] do
      let x := (d + 1) % 3; let y := (d + 2) % 3
      for s in [0:2] do
        -- (Along x, the others being y and d; along y, the others d and x.)
        let l := #[x * 4 + 2 * s, y * 4 + s + 2, x * 4 + 1 + 2 * s, y * 4 + s].filter (cut[·]!)
        if l.size = 2 then links := links.push (l[0]!, l[1]!)
        if l.size = 4 then
          let i := corner d 0 0 s; let p := spot i; let q := spot (corner d 1 1 s)
          links := if (g (p.mix q 0.5) ≥ 0) == look i then links ++ #[(l[0]!, l[1]!), (l[2]!, l[3]!)] else links ++ #[(l[3]!, l[0]!), (l[1]!, l[2]!)]
    for (a, b) in links do
      let ga := group[a]!; let gb := group[b]!
      if ga != gb then group := group.map fun k => if k = gb then ga else k
    let mut mine := Array.replicate 12 0
    for r in [0:12] do
      let l := (Array.range 12).filter fun e => cut[e]! && group[e]! = r
      if l.isEmpty then continue
      let mut sum : Pt := ⟨0, 0, 0⟩
      for e in l do
        let d := e / 4
        let p := spot (corner d (e % 2) (e / 2 % 2) 0); let q := spot (corner d (e % 2) (e / 2 % 2) 1)
        let mut a := 0.0; let mut b := 1.0; let s := g p ≥ 0
        for _ in [0:40] do
          let m := (a + b) / 2
          if (g (p.mix q m) ≥ 0) == s then a := m else b := m
        sum := sum + p.mix q ((a + b) / 2)
      let mut p := sum.smul (1 / l.size.real)
      let low := spot lo; let high := spot hi
      for _ in [0:20] do
        let mut d := grad p
        for i in [0:3] do if lo[i]! = hi[i]! then d := Pt.set d i 0
        let q := onto0 g p d.unit
        -- (Kept to its box, or one beside it could have it.)
        let q' := lower (upper q low) high
        let done := (q - q').len < 1e-13
        p := q'
        if done then break
      for e in l do mine := mine.set! e spots.size
      spots := spots.push p
    parts := parts.set! (box c) mine
  -- The line on the surface from one place to another, each way the same.
  let side := fun (a b : Nat) =>
    let flip := b < a
    let p := spots[min a b]!; let q := spots[max a b]!
    let d := Id.run do
      let mut d := grad (p.mix q 0.5)
      for i in [0:3] do
        if p.get i == q.get i && (p.get i == 0 || p.get i == 1) then d := Pt.set d i 0
      return d.unit
    fun (t : Float) => let t := if flip then 1 - t else t
      if t ≤ 0 then p else if t ≥ 1 then q else onto (p.mix q t) d
  let mut out := #[]
  for d in [0:3] do
    let x := (d + 1) % 3; let y := (d + 2) % 3
    for a in [0:ns[x]! + 1] do for b in [0:ns[y]! + 1] do for k in [0:ns[d]!] do
      let i := ((#[0, 0, 0].set! d k).set! x a).set! y b
      if look i == look (i.set! d (k + 1)) then continue
      let of := fun (p q : Nat) =>
        let c := ((#[0, 0, 0].set! d (k + 1)).set! x (a + p)).set! y (b + q)
        (parts[box c]!)[d * 4 + (1 - p) + 2 * (1 - q)]!
      let l := #[of 0 0, of 1 0, of 1 1, of 0 1]
      let c := l.map (spots[·]!)
      if (c[0]! - c[2]!).len < 1e-9 || (c[1]! - c[3]!).len < 1e-9 then continue
      let s0 := side l[0]! l[1]!; let s1 := side l[1]! l[2]!; let s2 := side l[3]! l[2]!; let s3 := side l[0]! l[3]!
      let n := (grad ((c[0]! + c[1]! + c[2]! + c[3]!).smul 0.25)).unit
      out := out.push fun (u v : Float) =>
        let p := (s0 u).mix (s2 u) v + (s3 v).mix (s1 v) u - ((c[0]!).mix c[1]! u).mix ((c[3]!).mix c[2]! u) v
        onto p n
  return out

/-! ### A sheet that is slow to work out, as one that is not -/

/-- Places of a sheet at the squares of a net that is finer to its borders, so many each way. -/
structure Net2 where
  n : Nat
  m : Nat
  us : FloatArray
  vs : FloatArray
  /-- three numbers to each place, along `v` first -/
  pts : FloatArray

/-- The weight of each place at `t`, and at the end what they come to together. (Written as functions that call
themselves, here and below, for what a loop carries along is put in memory at each step.) -/
def Net2.shares (n : Nat) (xs : FloatArray) (t : Float) : Nat → Float → FloatArray → FloatArray
  | 0, sum, l => l.push sum
  | k + 1, sum, l =>
    let i := n - k
    let e := t - xs.get! i
    -- (At a place itself all the weight is its.)
    let w := (if i % 2 = 0 then 1.0 else -1.0) * (if i = 0 || i = n then 0.5 else 1.0) / (if e == 0 then 1e-100 else e)
    shares n xs t k (sum + w) (l.push w)

/-- The places with their weights, row after row: `i`, `j` the place that is next and `k` its first number. -/
def Net2.sum (m : Nat) (a b pts : FloatArray) : Nat → Nat → Nat → Nat → Float → Float → Float → Float → Pt
  | 0, _, _, _, _, x, y, z => ⟨x, y, z⟩
  | left + 1, i, j, k, ai, x, y, z =>
    let w := ai * b.get! j
    let x := x + w * pts.get! k; let y := y + w * pts.get! (k + 1); let z := z + w * pts.get! (k + 2)
    if j = m then sum m a b pts left (i + 1) 0 (k + 3) (a.get! (i + 1)) x y z else sum m a b pts left i (j + 1) (k + 3) ai x y z

def Net2.at_ (g : Net2) (u v : Float) : Pt :=
  let a := shares g.n g.us u (g.n + 1) 0 (FloatArray.emptyWithCapacity (g.n + 2))
  let b := shares g.m g.vs v (g.m + 1) 0 (FloatArray.emptyWithCapacity (g.m + 2))
  (sum g.m a b g.pts ((g.n + 1) * (g.m + 1)) 0 0 0 (a.get! 0) 0 0 0).smul (1 / (a.get! (g.n + 1) * b.get! (g.m + 1)))

def netPlaces (n : Nat) : FloatArray :=
  ⟨(Array.range (n + 1)).map fun i => if i = 0 then 0 else if i = n then 1 else (1 - (pi * i.real / n.real).cos) / 2⟩

def net2 (f : Float → Float → Pt) (n m : Nat) : Net2 := Id.run do
  let us := netPlaces n; let vs := netPlaces m
  let mut pts := FloatArray.emptyWithCapacity (3 * (n + 1) * (m + 1))
  for i in [0:n + 1] do for j in [0:m + 1] do
    let p := f (us.get! i) (vs.get! j)
    pts := ((pts.push p.x).push p.y).push p.z
  return ⟨n, m, us, vs, pts⟩

/-- How many places along a curve hold it to `tol`, if 16 do; and how far off it is with the most that were tried. -/
def placesFor (f : Path) (tol : Float) : Option Nat × Float := Id.run do
  let tests := #[0.043, 0.21, 0.43, 0.57, 0.86, 0.969]
  let true_ := tests.map f
  let mut off := 1e300
  for n in [1, 2, 4, 6, 9, 12, 16] do
    let g := net2 (fun u _ => f u) n 0
    off := 0
    for i in [0:tests.size] do
      if off < tol || n = 16 then off := max off (g.at_ tests[i]! 0.5 - true_[i]!).len
    if off < tol then return (some n, off)
  return (none, off)

/-- The places where a sheet's fold turns back on itself, and it goes on from there through itself: along a fold its two ways
are one, so there is a way to go in its numbers that moves it nowhere, and at such a place the fold runs that way
too. What meets is on either side of the place along that way: whether that is more along the first number. It opens by
the fourth power of the way from there, so little that a sheet near the true one has its own well off the true one's:
they are looked for on the near one, as that is quick, and found on the true.

And the places alone where one way moves a sheet nowhere, not on a fold: what is square to it turns right round about them,
and it goes on from there through itself as well. An edge that slides along itself for a moment draws one, and the two faces
it is between end there too: a corner for all, so by both numbers. -/
def tails (near true_ : Float → Float → Pt) : Array (Float × Float × Bool × Bool) := Id.run do
  let mut out := #[]
  let ways := fun (f : Float → Float → Pt) (u v : Float) => (Path.rate (f · v) u, Path.rate (f u ·) v)
  let n := 8
  let at_ := fun (i : Nat) => (i.real + 0.03) / (n.real - 0.94)
  let net := (Array.range n).map fun i => (Array.range n).map fun j => let (a, b) := ways near (at_ i) (at_ j); a.cross b
  for i in [1:n] do for j in [1:n] do
    let l := #[net[i - 1]![j - 1]!, net[i]![j - 1]!, net[i - 1]![j]!, net[i]![j]!]
    let z := (l.foldl (fun m p => if p.len > m.len then p else m) l[0]!)
    if l.all fun (p : Pt) => (0.0 : Float) < p.dot z then continue
    let z := z.smul (1 / z.dot z)
    let (u0, v0) := ((at_ (i - 1) + at_ i) / 2, (at_ (j - 1) + at_ j) / 2)
    let inside := fun (t : Float) => t > 1e-4 && t < 1 - 1e-4
    let (a, b) := ways near u0 v0
    let d := (if a.len > b.len then a else b).unit
    let stops := fun f x => root (fun x =>
      let (a, b) := ways f x[0]! x[1]!; let p := (a.smul x[2]!.cos + b.smul x[2]!.sin).smul (1 / (a.len + b.len))
      #[p.x, p.y, p.z]) x 1 1e-7
    let alone := do
      let x ← (stops near #[u0, v0, Float.atan2 (-(a.dot d)) (b.dot d)]).bind (stops true_)
      let (u, v, c, s) := (x[0]!, x[1]!, x[2]!.cos, x[2]!.sin)
      let h := 1e-4
      let n := fun (p q : Float) => let (a, b) := ways true_ (u + h * p) (v + h * q); (a.cross b).unit
      guard (((n c s).cross (n (-s) c)).len > 0.1)
      return (u, v)
    if let some (u, v) := alone then
      if inside u && inside v && !out.any (fun (x, y, _) => (x - u).abs + (y - v).abs < 1e-4) then out := out.push (u, v, true, true)
      continue
    -- The way that moves it nowhere, and how much the sheet covers.
    let still := fun f (u v : Float) => let (a, b) := ways f u v; let (x, y) := (b.dot d, -(a.dot d)); let k := 1 / (x * x + y * y).sqrt; (x * k, y * k)
    let much := fun f (u v : Float) => let (a, b) := ways f u v; (a.cross b).dot z
    -- (That is a rate of rates of rates, which a true sheet, itself known by rates, has to a few digits only: over
    -- steps long enough to tell, as far as there is room for them.)
    let found := fun f x => root (fun x =>
      let (u, v) := (x[0]!, x[1]!); let (p, q) := still f u v
      let on := fun (s : Float) => much f (u + s * p) (v + s * q)
      let h : Float := max 1e-3 (min 1e-2 (0.4 * min (min u (1 - u)) (min v (1 - v))))
      #[on 0, ((on h - on (-h)) * 8 - (on (2 * h) - on (-2 * h))) / (12 * h)])
      x (2 / n.real) 1e-4 1e-3
    if let some x := (found near #[u0, v0]).bind (found true_) then
      let (u, v) := (x[0]!, x[1]!)
      let (p, q) := still near u v
      if inside u && inside v then out := out.push (u, v, p.abs > q.abs, p.abs ≤ q.abs)
  return out

/-- A sheet as such nets, as many as hold it to `tol`: halved only across the way it is held the worst. Where one would
go through itself it is cut, and that before all else, so that none is halved by chance beside such a place. -/
def netted (f : Float → Float → Pt) (tol : Float) : Array Skin := Id.run do
  -- (On a plain surface it is that as it is, and needs no net unless it goes through itself.)
  let form := (⟨f, .spline⟩ : Skin).plainly (tol * 1e-2)
  -- (A flat one its net is as good as, and one told to be flat may be taken for wider than it is.)
  if !(form matches .spline) && !(form matches .plane ..) then
    let s : Skin := ⟨f, form⟩
    let turns := (Array.range 256).map fun i =>
      let u := ((i / 16).real + 0.47) / 16; let v := ((i % 16).real + 0.53) / 16
      let (a, b) := s.rates u v; let n := a.cross b
      (form.normal (s.at_ u v)).elim 0.0 fun z => n.dot z / (a.len * b.len + 1e-300)
    if turns.all (· > 1e-6) || turns.all (· < -1e-6) then return #[s]
  let halves := fun (a b c d : Float) (deep : Nat) (x y : Float) (first : Bool) =>
    if first then #[(a, x, c, d, deep + 1), (x, b, c, d, deep + 1)] else #[(a, b, c, y, deep + 1), (a, b, y, d, deep + 1)]
  let mut cuts : Array (Float × Float × Bool × Bool) := #[]
  let mut out := #[]
  -- (What each part came to, net and turns or halving, which no cut changes: the parts no new cut goes through are the same
  -- in the next round.)
  let mut seen : Array ((Float × Float × Float × Float × Nat) × Option (Net2 × Array (Float × Float × Bool × Bool)) × Bool) := #[]
  for _ in [0:4] do
    out := #[]
    let before := cuts.size
    let mut todo := cuts.foldl (init := #[(0.0, 1.0, 0.0, 1.0, 0)]) fun l (x, y, byU, byV) => l.flatMap fun (a, b, c, d, deep) =>
      if a < x && x < b && c < y && y < d then
        (if byU then halves a b c d deep x y true else #[(a, b, c, d, deep)]).flatMap fun (a, b, c, d, deep) =>
          if byV then halves a b c d deep x y false else #[(a, b, c, d, deep)]
      else #[(a, b, c, d, deep)]
    for _ in [0:1024] do
      let some (a, b, c, d, deep) := todo.back? | break
      todo := todo.pop
      let key := (a, b, c, d, deep)
      let (made, first) ← match seen.find? (·.1 == key) with
        | some (_, r) => pure r
        | none =>
          let part := fun (u v : Float) => f (a + (b - a) * u) (c + (d - c) * v)
          let most := fun (l : Array (Option Nat × Float)) => l.foldl (init := (some 1, 0.0)) fun (m, e) (x, f) =>
            ((match m, x with | some m, some x => some (max m x) | _, _ => none), max e f)
          let (n, e) := most (#[0.0, 0.37, 0.71, 1].map fun v => placesFor (fun u => part u v) tol)
          let (m, f) := most (#[0.0, 0.37, 0.71, 1].map fun u => placesFor (fun v => part u v) tol)
          let net := net2 part (n.getD 16) (m.getD 16)
          let holds := n.isSome && m.isSome && #[(0.53, 0.21), (0.17, 0.55), (0.86, 0.84)].all fun (u, v) => (net.at_ u v - part u v).len < 4 * tol
          let r := if !holds && deep < 12 then (none, decide (e > f)) else (some (net, tails net.at_ part), false)
          seen := seen.push (key, r)
          pure r
      let some (net, turns) := made | todo := todo ++ halves a b c d deep ((a + b) / 2) ((c + d) / 2) first; continue
      out := out.push ⟨net.at_, .spline⟩
      -- (One that was cut at is found again beside the cut.)
      for (u, v, by_) in turns do
        let (x, y) := (a + (b - a) * u, c + (d - c) * v)
        if !cuts.any fun (p, q, _) => (x - p).abs < 1e-3 && (y - q).abs < 1e-3 then cuts := cuts.push (x, y, by_)
    if cuts.size = before then break
  return out

/-! ### The sweep -/

/-- Whether a curve lies all along another. -/
def Path.within (f g : Path) (tol : Float) : Bool :=
  let l := (Array.range 33).map fun i => g (i.real / 32)
  #[0.0, 0.29, 0.63, 1].all fun t =>
    let p := f t
    let i := (Array.range 33).foldl (fun k i => if (l[i]! - p).len < (l[k]! - p).len then i else k) 0
    (g (nearest g p (i.real / 32)) - p).len < tol

/-- What is told of a body in a box: by how far its middle is from the body's sheets if that is further than the box is wide
(then all of the box is on that side, and no nearer to them by more than it is from its middle), or as the body tells it,
or by its eight halves. Each is worked out the first time a place in it is asked, and kept. -/
inductive Far where
  | off (d : Float)
  | near
  | halves (kids : Array (Thunk Far))
instance : Inhabited Far := ⟨.near⟩

/-- The middle of the `i`th half, `k` each way, of a box about `c`. -/
def Far.toward (c : Pt) (k : Float) (i : Nat) : Pt :=
  c + ⟨if i % 2 = 0 then -k else k, if i / 2 % 2 = 0 then -k else k, if i / 4 = 0 then -k else k⟩

/-- The boxes about `c`, `h` each way from it, for a body whose `side` is how far a place is from its sheets: halved till they
are less than `least`. -/
partial def Far.make (side : Pt → Float) (least : Float) (c : Pt) (h : Float) : Far :=
  let d := side c
  -- (Its corners are `h √3` off; and a little over, for how near `side` is told.)
  if d.abs > 1.8 * h then .off d else if h < least then .near else
    .halves ((Array.range 8).map fun i => Thunk.mk fun _ => make side least (Far.toward c (h / 2) i) (h / 2))

/-- How far a place in such a box is from the sheets, on its side: as the body tells it, or no further than that. -/
partial def Far.side (f : Far) (side : Pt → Float) (c : Pt) (h : Float) (p : Pt) : Float :=
  match f with
  | .off d => let e := (p - c).len; if d > 0 then d - e else d + e
  | .near => side p
  | .halves kids =>
    let i := (if p.x < c.x then 0 else 1) + (if p.y < c.y then 0 else 2) + (if p.z < c.z then 0 else 4)
    (kids[i]!).get.side side (Far.toward c (h / 2) i) (h / 2) p

/-- The same body, told by how far a place is from its sheets and not only on which side: as far as that is or less, and just
so far next to them; and its sheets only as far as its faces are on them, a little more, and none that no face is on, which
are still all it needs. A body told by its sides alone (as `closed` is) is to be this before it is carried along: how far a
place is off it then tells when it comes there, and that may be for a moment. (Away from its sheets that is told by boxes,
as `Far`, which is quick; outside all of them, if the body is, by how far a place is from them.) -/
def Shape.measured (s : Shape) : Shape :=
  let rough := (s.skins.map fun (k : Skin) => Task.spawn fun _ => let g := k.grid 1e300; (g.lo, g.hi)).map Task.get
  let size := (rough.foldl (fun (m : Pt) (b : Pt × Pt) => upper m b.2) rough[0]!.2 - rough.foldl (fun (m : Pt) (b : Pt × Pt) => lower m b.1) rough[0]!.1).len
  -- (Of each sheet the parts its faces are on, by the numbers their borders take up there; all of it, if it has a face with
  -- no border, or if its faces are not found. And a part a face is found on at its middle all the same.)
  let onFaces : Array (Option (Array (Float × Float × Float × Float))) := match s.net with
    | .ok n => if n.skins.size != s.skins.size then s.skins.map fun _ => none else
      (n.faces.groupByKey (·.skin)).fold (init := s.skins.map fun _ => some #[]) fun acc j fs =>
        acc.modify j fun had => do
          let had ← had
          let boxes ← fs.mapM fun (f : Face) => do
            let l := f.loops.flatMap (trail n.pieces)
            if l.isEmpty then none
            return l.foldl (fun (a, b, c, d) (u, v) => (min a u, max b u, min c v, max d v)) (1e300, -1e300, 1e300, -1e300)
          return had ++ boxes
    | .error _ => s.skins.map fun _ => none
  -- (Each sheet then as much of it as that takes up, a part of it more each way; none, if no face is on it.)
  let kept : Array (Option Skin) := (s.skins.zip onFaces).map (fun ((k, on) : Skin × Option (Array (Float × Float × Float × Float))) =>
    Task.spawn fun _ => match on with
      | none => some k
      | some l =>
        let g := k.grid (size / 32)
        let l := l ++ (g.cells.filter fun (c : Patch) => (lookAt k s.side c.u c.v (size * 1e-6)).isSome).map fun (c : Patch) => (c.u, c.u, c.v, c.v)
        if l.isEmpty then none else
          let (a, b, e, f) := l.foldl (fun (a, b, e, f) (a', b', e', f') => (min a a', max b b', min e e', max f f')) (1e300, -1e300, 1e300, -1e300)
          let a := max 0 (a - 1 / g.nu.real); let b := min 1 (b + 1 / g.nu.real)
          let e := max 0 (e - 1 / g.nv.real); let f := min 1 (f + 1 / g.nv.real)
          if a == 0 && b == 1 && e == 0 && f == 1 then some k else some ⟨fun u v => k.at_ (a + (b - a) * u) (e + (f - e) * v), k.form⟩)
    |>.map Task.get
  let skins := kept.filterMap id
  let cells : Array (Skin × Patch) := (skins.map fun (k : Skin) => Task.spawn fun _ =>
    (k.grid (size / 32)).cells.map fun (c : Patch) => (k, c)).flatMap Task.get
  let tree := Boxes.of (cells.map fun ((_, c) : Skin × Patch) => (c.lo, c.hi))
  let exact := fun p =>
    let d := Boxes.nearest p (fun (i : Nat) =>
      let (k, c) := cells[i]!
      -- (From further off than it is wide its box tells enough.)
      let off := offBox c.lo c.hi p
      if off > (c.hi - c.lo).len then off else
        let (u, v) := k.foot p c.u c.v; (k.at_ u v - p).len) tree size
    if s.side p < 0 then -d else d
  let lo := rough.foldl (fun (m : Pt) (b : Pt × Pt) => lower m b.1) rough[0]!.1
  let hi := rough.foldl (fun (m : Pt) (b : Pt × Pt) => upper m b.2) rough[0]!.2
  let c := lo.mix hi 0.5; let h := 1.01 * max (hi.x - lo.x) (max (hi.y - lo.y) (hi.z - lo.z)) / 2
  let root := Far.make exact (size / 512) c h
  let shut := (Array.range 8).all fun i => s.side (Far.toward c h i) > 0
  ⟨skins, fun p =>
    let off := offBox (c - ⟨h, h, h⟩) (c + ⟨h, h, h⟩) p
    if off > 0 then (if shut then off else exact p) else root.side exact c h p, s.plain⟩

/-- The edges of a body that stand out, each as a curve. -/
def outEdges (body : Shape) (size : Float) : Array Path := Id.run do
  let skins := body.skins
  let outs := skins.map fun s => s.looksOut body.side (size * 1e-5)
  let mut out := #[]
  for e in seams skins size do
    if e.owners.size != 2 then continue
    let m := e.knots[e.knots.size * 4 / 9]!
    let normal := fun (slot : Nat) =>
      let j := e.owners[slot]!; let s := skins[j]!
      let u := max 1e-7 (min (1 - 1e-7) m.par[2 * slot]!); let v := max 1e-7 (min (1 - 1e-7) m.par[2 * slot + 1]!)
      let n := (s.normal u v).unit
      if outs[j]! then n else -n
    let n0 := normal 0; let n1 := normal 1
    if (n0.cross n1).len < 1e-6 then continue
    let h := size * 1e-5
    let both := (n0 + n1).unit.smul h; let off := (n0 - n1).unit.smul h
    if !(body.side (m.p - both) < 0 && body.side (m.p + both) > 0 && body.side (m.p + off) > 0 && body.side (m.p - off) > 0) then continue
    let s := skins[e.owners[0]!]!
    let a := e.knots[0]!.par; let b := e.knots.back!.par
    let byU := (b[0]! - a[0]!).abs > (b[1]! - a[1]!).abs
    out := out.push fun t => s.at_ (if byU then a[0]! + (b[0]! - a[0]!) * t else a[0]!) (if byU then a[1]! else a[1]! + (b[1]! - a[1]!) * t)
  return out

/-- What a body draws under a motion taken in so many parts, each face by its branches, or else by a net of `net` boxes
each way (the motion is to go on smoothly past its ends, or it will be by that); its ends left out if they are `clear` of
all it is put to. What it draws is held to it by `held` for a shape of size one, or by `tol` for a body known no better. -/
def Motion.sweep (m : Motion) (body : Shape) (times : Nat := 4) (net : Nat := 3) (clear : Bool := false) (tol : Float := held) : Shape :=
  let skins := body.skins
  let spots := skins.flatMap fun (s : Skin) => s.places.1
  let lo := spots.foldl lower spots[0]!; let hi := spots.foldl upper spots[0]!
  let size := (hi - lo).len
  let corners := #[lo.x, hi.x].flatMap fun x => #[lo.y, hi.y].flatMap fun y => #[lo.z, hi.z].map fun z => (⟨x, y, z⟩ : Pt)
  let rate := 1.02 * ((Array.range 65).flatMap fun i => corners.map fun p => (m.way (i.real / 64) p).len).foldl max 1e-300
  let twist := m.twists corners size rate
  let faces := skins.map fun s => Task.spawn fun _ =>
    -- (Each in its own share of the speed, its normal by the body's own numbers: how its own way goes across it.)
    let g := fun (p : Pt) =>
      let q := s.at_ p.x p.y; let n := match s.form with | .plane _ z => z | _ => (s.normal p.x p.y).unit
      match twist with
      | some f => let (w, a) := f p.z; (w + a.cross q).dot n / rate
      | none => (m.way p.z q).dot (m.move p.z (q + n) - m.move p.z q) / rate
    let most := (Array.range 5).foldl (fun k i => (Array.range 5).foldl (fun k j => (Array.range 5).foldl (fun k l =>
      max k (g ⟨0.07 + 0.21 * i.real, 0.05 + 0.22 * j.real, 0.03 + 0.23 * l.real⟩).abs) k) k) 0
    -- (A flat one that keeps to its own plane draws a part of that.)
    if most < 1e-9 then match s.form with
      | .plane _ z =>
        let o := m.move 0.5 (s.at_ 0.5 0.5); let z := (m.move 0.5 (s.at_ 0.5 0.5 + z) - o).unit
        let x := (z.across.smul 0.8 + (z.cross z.across).smul 0.6); let far := rate + 2 * size
        #[flat (o + x.smul 0.0123) (x.smul far) ((z.cross x).smul far)]
      | _ => #[]
    else
      -- (Under a twist that is `w·n + ω·(q × n)`: at a place of the face, two ways and then the time alone.)
      let along := match twist with
        | some f => fun (u v : Float) =>
          let q := s.at_ u v; let n := match s.form with | .plane _ z => z | _ => (s.normal u v).unit
          let a := n.smul (1 / rate); let b := (q.cross n).smul (1 / rate)
          fun (t : Float) => let (w, o) := f t; w.dot a + o.dot b
        | none => fun u v t => g ⟨u, v, t⟩
      (((match branches g along with | some l => l | none => level3 g net net times along) : Array (Float → Float → Pt)).map fun (f : Float → Float → Pt) => Task.spawn fun _ =>
        netted (fun u v => let p := f u v; m.move p.z (s.at_ p.x p.y)) (size * tol)).flatMap Task.get
  -- (And those where its sheets run through each other, which no two have as a border.)
  let known := outEdges body size
  let crossed : Array Path := if body.plain.isWhole then #[] else
    ((body.creases fun _ => true).filter fun (e : Crease) => e.convex && !known.any fun (f : Path) => Path.within e.path f (size * 1e-7)).map (·.path)
  let edges := (known ++ crossed).map fun (e : Path) => Task.spawn fun _ => (Array.range times).flatMap fun k =>
    netted (fun u v => m.move ((k.real + v) / times.real) (e u)) (size * tol)
  let put := fun (t : Float) => skins.map fun k => (⟨fun u v => m.move t (k.at_ u v), k.form.map (m.move t)⟩ : Skin)
  let ends := if clear then #[] else put 0 ++ put 1
  -- (As deep as the body is there at some time: what is all within the solid bounds nothing.)
  let deep := fun (p : Pt) => (Array.range 65).foldl (init := 1e300) fun (d : Float) (i : Nat) => min d (body.side (m.back (i.real / 64) p))
  let shown := ((faces.flatMap Task.get ++ edges.flatMap Task.get).map fun (s : Skin) => Task.spawn fun _ =>
    if s.isWithin deep then #[] else #[s]).flatMap Task.get
  ⟨shown ++ ends,
    fun p => least (fun t => body.side (m.back t p)) rate (max 256 (times * 128)), false⟩

/-! ### By what each face is

A ball carried over a surface draws that surface moved out by its radius each way. A ring is a
ball carried round a circle, a cylinder one carried along a line: what either draws under a motion
is the surface its circle or its line draws, so moved. A flat face touches along a line at each
moment, from one side of it to another, and draws what that line does. -/

/-- What a body touches along: a place of it and a moment, by two numbers from 0 to 1. -/
abbrev Wall := Float → Float → Pt × Float

/-- The way something goes. If it is nothing at 0, and goes through it there, what it comes to: by its ways on both
sides, which are each other's opposites. -/
def wayFrom (g : Float → Pt) (s : Float) : Pt :=
  if s != 0 || (g 0).len > 1e-6 * (g 2e-3).len then (g s).unit else
    let at_ := fun (k : Float) => ((g (k * 2e-3)).unit - (g (k * -2e-3)).unit).smul 0.5
    ((at_ 1).smul 15 - (at_ 2).smul 6 + at_ 3).unit

/-- The way out from a place `x + s` of a curve of a body to where all that is near it touches, about a place `x` that goes
along the curve all the time: smooth over that. -/
def Motion.touch (m : Motion) (f : Path) (x s t : Float) : Pt :=
  let y := wayFrom (fun s => (f.rate (x + s)).cross (m.own t (f (x + s)))) s
  if s < 0 then -y else y

/-- How far from such a place what is drawn turns back, so far out: there it goes one way by the curve and by the time. -/
def Motion.turnsBack (m : Motion) (f : Path) (x d t : Float) : Float := Id.run do
  let at_ := fun (s t : Float) => m.move t (f (x + s) + (m.touch f x s t).smul d)
  let h := 1e-3
  let rate := fun (g : Float → Pt) => ((g h - g (-h)).smul 8 - (g (2 * h) - g (-2 * h))).smul (1 / (12 * h))
  let turn := fun (s : Float) =>
    let a := rate fun e => at_ (s + e) t; let b := rate fun e => at_ s (t + e)
    let p := m.move t (f (x + s)); (a.cross b).dot (at_ s t - p)
  let mut a := 0.0; let mut b := 1e-2; let mut fa := turn a; let mut fb := turn b
  for _ in [0:12] do
    let c := b - fb * (b - a) / (fb - fa)
    if !(c.abs < 0.1) then return 0
    a := b; fa := fb; b := c; fb := turn c
    if (b - a).abs < 1e-11 then break
  return b

/-- How far round the place from its way out it is turned back where that place is at a time. -/
def Motion.turnsBackAt (m : Motion) (f : Path) (x d : Float) (back : Float → Float) (t : Float) : Float := Id.run do
  let z := (f.rate x).unit; let y := (m.touch f x 0 t).smul (if d > 0 then 1 else -1)
  let seen := fun (e : Float) =>
    let s := back e
    m.back t (m.move e (f (x + s) + (m.touch f x s e).smul d)) - f x
  let goes := (m.own t (f x)).dot z
  let mut e := t
  for _ in [0:12] do
    let far := (seen e).dot z / goes
    e := e - far
    if far.abs < 1e-12 then break
  let p := seen e
  return Float.atan2 (p.dot (z.cross y)) (p.dot y)

/-- Where, from `x` to `y`, what depends on a place and a time comes the nearest to nothing, for each time from `t0` to `t1`,
and the logarithm of how far from there it is twice that: none where that is nowhere under a 32nd of the way from `x`
to `y`, which a net halved a few times holds as it is (either way it is the same surface). Its way turns about there, however near it comes, as `sinh` goes: evenly, if the
places are counted so. -/
def nearMiss (w : Float → Float → Pt) (x y t0 t1 : Float) : Option Table := do
  let n := 32; let h := 1e-4
  let at_ := fun (i j : Nat) => (x + (y - x) * i.real / n.real, j.real / n.real)
  let (_, i, j) := (Array.range (n + 1)).foldl (init := (1e300, 0, 0)) fun l i => (Array.range (n + 1)).foldl (init := l) fun (far, a, b) j =>
    let (u, v) := at_ i j; let d := (w u (t0 + (t1 - t0) * v)).len
    if d < far then (d, i, j) else (far, a, b)
  let found := fun (u v : Float) => Id.run do
    let t := t0 + (t1 - t0) * v; let mut u := u
    for _ in [0:20] do
      let (a, b, c) := (w (u - h) t, w u t, w (u + h) t)
      let d := (c.dot c - a.dot a) / (2 * h); let bend := (c.dot c + a.dot a - 2 * b.dot b) / (h * h)
      if !(bend > 0) then return none
      let e := d / bend; u := u - max (-0.05) (min 0.05 e)
      if e.abs < 1e-13 then break
    return some (u, (w u t).len / ((w (u + h) t - w (u - h) t).len / (2 * h)))
  let (u, v) := at_ i j
  let _ ← found u v
  -- (Followed from there both ways.)
  let steps := 4 * n
  let mut l := Array.replicate (steps + 1) u
  for (to, many) in [(1.0, steps - 4 * j), (-1, 4 * j)] do
    let mut u := u
    for k in [0:many + 1] do
      let i := (4 * j).real + to * k.real
      (u, _) ← found u (i / steps.real)
      l := l.set! i.round.toUInt64.toNat u
  let seeds := l
  let near := (Array.range (steps + 1)).foldl (fun m k => min m ((found seeds[k]! (k.real / steps.real)).getD (0, 1e300)).2) 1e300
  guard (near < (y - x).abs / 32)
  return tabled (fun v => match found seeds[(v * steps.real).round.toUInt64.toNat]! v with
    | some (u, e) => ⟨u, e.log, 0⟩
    | none => ⟨seeds[0]!, 0, 0⟩) 1e-9

/-- What all that is within `r` of a closed curve of a body touches along: each side of the curve square to how it
goes. Where it goes along itself that is no way at all, and beside it every way there is. Such moments are places
by themselves, the way turning once about each, or a place of the curve all the time, where it turns round. The
sheets are laid from those outwards, which is smooth; a sheet's inner border is then a part of the curve's own
round section, along which what one side draws goes on into what the other does; or, where it turns round all the time,
into what that section draws. -/
def Motion.tube (m : Motion) (f : Path) (r : Float) (times : Nat := 2) : Array Wall := Id.run do
  let w := fun (u t : Float) => (f.rate u).cross (m.own t (f u))
  let n := 96
  let at_ := fun (i : Nat) => (i.real + 0.37) / n.real
  let net := (Array.range (n + 1)).map fun i => (Array.range (n + 1)).map fun j => w (at_ i) (j.real / n.real)
  let scale := net.foldl (fun k l => l.foldl (fun k p => max k p.len) k) 1e-300
  -- The places where it is nothing all the time.
  let lines := (Array.range n).filterMap fun i =>
    if !(Array.range (n + 1)).all fun j => net[i]![j]!.dot net[i + 1]![j]! < 0 then none else
      let t := 0.31; let z := w (at_ (i + 1)) t - w (at_ i) t
      match root (fun x => #[(w x[0]! t).dot z / (z.len * scale)]) #[(at_ i + at_ (i + 1)) / 2] (1 / n.real) 1e-12 with
      | some x => if #[0.0, 0.47, 1].all fun t => (w x[0]! t).len < 1e-9 * scale then some x[0]! else none
      | none => none
  let round := fun (x : Float) => x - x.round                  -- (How far round, the shorter way.)
  -- The moments where it is nothing at a place.
  let mut spots : Array (Float × Float) := #[]
  for i in [0:n] do for j in [0:n] do
    let u := (at_ i + at_ (i + 1)) / 2; let t := (j.real + 0.5) / n.real
    if lines.any fun x => (round (x - u)).abs < 1 / n.real then continue
    let a := (f.rate u).across; let b := (f.rate u).unit.cross a
    let turn := fun (p q : Pt) =>
      let (x, y, s, c) := (p.dot a, p.dot b, q.dot a, q.dot b)
      Float.atan2 (x * c - y * s) (x * s + y * c)
    let (p, q, s, c) := (net[i]![j]!, net[i + 1]![j]!, net[i + 1]![j + 1]!, net[i]![j + 1]!)
    if (turn p q + turn q s + turn s c + turn c p).abs < pi then continue
    if let some x := root (fun x => let k := w x[0]! x[1]!; #[k.dot a / scale, k.dot b / scale]) #[u, t] (2 / n.real) 1e-12 then
      spots := spots.push (x[0]!, x[1]!)
  -- Stretches of time, those with such moments, at most an eighth to each side, between the others.
  spots := spots.qsort (·.2 < ·.2)
  let mut bands : Array (Float × Float × Array (Float × Float)) := #[]
  let mut from_ := 0.0
  let mut k := 0
  while k < spots.size do
    let mut l := #[spots[k]!]
    while k + l.size < spots.size && spots[k + l.size]!.2 - l.back!.2 < 1 / 16 do l := l.push spots[k + l.size]!
    k := k + l.size
    let a := max from_ (l[0]!.2 - 1 / 8)
    let next := if k < spots.size then (l.back!.2 + spots[k]!.2) / 2 else 1
    let b := min next (l.back!.2 + 1 / 8)
    if a > from_ then bands := bands.push (from_, a, #[])
    bands := bands.push (a, b, l); from_ := b
  if from_ < 1 then bands := bands.push (from_, 1, #[])
  let mut out : Array Wall := #[]
  for (t0, t1, l) in bands do
    let parts := max 1 ((t1 - t0) * times.real).ceil.toUInt64.toNat
    -- A place that goes along the curve all the time touches all round it: a quarter at a time, from where what is
    -- drawn on either side of it turns back to where that does on the other.
    let at_ := fun (l : Table) (t : Float) => (l.at_ ((t - t0) / (t1 - t0))).x
    let turns := lines.map fun x =>
      let told := fun (g : Float → Float) => tabled (fun v => ⟨g (t0 + (t1 - t0) * v), 0, 0⟩) 1e-9
      let side := fun (d : Float) => let back := told (m.turnsBack f x d); (back, told (m.turnsBackAt f x d (at_ back)))
      (x, side r, side (-r))
    for (x, one, two) in turns do
      let z := (f.rate x).unit
      for p in [0:parts] do
        for q in [0:4] do
          out := out.push fun s v =>
            let t := t0 + (t1 - t0) * (p.real + v) / parts.real
            let a := at_ one.2 t; let b := pi + at_ two.2 t
            let (a, b) := if q < 2 then (a, b) else (b, a + 2 * pi)
            let a := a + (b - a) * ((q % 2).real + s) / 2; let y := m.touch f x 0 t
            (f x + (y.smul a.cos + (z.cross y).smul a.sin).smul r, t)
    for d in #[r, -r] do
      let put := fun (u t : Float) (z : Pt) => (f u + z.smul d, t)
      let mut cuts : Array (Float × Bool) := lines.map (·, true)
      for (u, t) in l do
        let h := ((l.map (·.1)).filter (· != u) ++ lines).foldl (fun h x => min h (0.4 * (round (x - u)).abs)) (1 / 8)
        cuts := cuts ++ #[(u - h, false), (u + h, false)]
        let box := #[(u - h, t0), (u + h, t0), (u + h, t1), (u - h, t1)]
        for i in [0:4] do
          let (a, c) := box[i]!; let (b, e) := box[(i + 1) % 4]!
          out := out.push fun s v =>
            let at_ := fun (s : Float) => (u + s * (a + (b - a) * v - u), t + s * (c + (e - c) * v - t))
            let (x, y) := at_ s
            put x y (wayFrom (fun s => let (x, y) := at_ s; w x y) s)
      if cuts.isEmpty then cuts := #[(0, false)]
      -- All round: no part over a quarter, none with a place where it is nothing at both its ends.
      let turned := (cuts.map fun (x, h) => (x - x.floor, h)).qsort (·.1 < ·.1)
      for i in [0:turned.size] do
        let (a, hard) := turned[i]!
        let (b, last) := if i + 1 < turned.size then turned[i + 1]! else let (x, h) := turned[0]!; (x + 1, h)
        let mid := (a + b) / 2
        if l.any fun (u, _) => (round (u - mid)).abs < 1e-9 then continue
        let many := max (if hard && last then 2 else 1) ((b - a) * 4 - 1e-9).ceil.toUInt64.toNat
        for q in [0:many] do
          let x := a + (b - a) * q.real / many.real; let y := a + (b - a) * (q.real + 1) / many.real
          -- (Counted from the end where it is nothing.)
          let (x, y) := if q + 1 = many && last && !(q = 0 && hard) then (y, x) else (x, y)
          let hard := turns.find? fun l => (round (l.1 - x)).abs < 1e-9
          for p in [0:parts] do
            let miss := if hard.isSome then none else
              nearMiss w x y (t0 + (t1 - t0) * p.real / parts.real) (t0 + (t1 - t0) * (p.real + 1) / parts.real)
            out := out.push fun s v =>
              let t := t0 + (t1 - t0) * (p.real + v) / parts.real
              match hard with
              | none =>
                let u := match miss with
                  | none => x + (y - x) * s
                  | some l =>
                    let k := l.at_ v; let e := k.y.exp; let a := ((x - k.x) / e).asinh; let b := ((y - k.x) / e).asinh
                    if s == 0 then x else if s == 1 then y else k.x + e * (a + (b - a) * s).sinh
                put u t (w u t).unit
              | some (_, one, two) =>
                let sign : Float := if y > x then 1 else -1
                let from_ := at_ (if sign * d > 0 then one else two).1 t
                let u := from_ + (y - x - from_) * s
                put (x + u) t ((m.touch f x u t).smul sign)
  return out

/-- What a flat face with four straight sides, or three, touches along: at each moment the line on
it where it goes along itself. A part for each stretch of time the line keeps to two sides. -/
def Motion.flats (m : Motion) (s : Skin) (z : Pt) : Array (Float × Float × (Float → Float → Pt)) := Id.run do
  let c := #[s.at_ 0 0, s.at_ 1 0, s.at_ 1 1, s.at_ 0 1]
  let l := (Array.range 4).filterMap fun i => if (c[i]! - c[(i + 3) % 4]!).len < 1e-12 * (c[0]! - c[2]!).len then none else some c[i]!
  let n := l.size
  -- (A corner that goes along the face all the time does so but for rounding, which is to change no side.)
  let still := l.map fun p => (Array.range 17).all fun i =>
    let w := m.own (i.real / 16) p; (z.dot w).abs ≤ 1e-11 * (w.len + p.len)
  let h := fun (t : Float) (k : Nat) => if still[k]! then 0.0 else z.dot (m.own t l[k]!)
  let up := fun (t : Float) => (Array.range n).map fun k => (h t k ≥ 0 : Bool)
  let steps := 400
  let place := fun (i : Nat) => if i = 0 then 0.0 else if i ≥ steps then 1.0 else (i.real + 0.137) / steps.real
  let mut cuts : Array Float := #[0]
  let mut was := up 0
  for i in [1:steps + 1] do
    let now := up (place i)
    if now != was then
      for k in [0:n] do
        if now[k]! != was[k]! then
          let mut a := place (i - 1); let mut b := place i
          for _ in [0:50] do
            let t := (a + b) / 2
            if (h t k ≥ 0 : Bool) == was[k]! then a := t else b := t
          cuts := cuts.push ((a + b) / 2)
    was := now
  cuts := (cuts.push 1).qsort (· < ·)
  let mut out := #[]
  for i in [1:cuts.size] do
    let a := cuts[i - 1]!; let b := cuts[i]!
    if b - a < 1e-9 then continue
    let sign := up ((a + b) / 2)
    let on := (Array.range n).filter fun k => sign[k]! != sign[(k + 1) % n]!
    if on.size != 2 then continue
    let end_ := fun (k : Nat) (t : Float) =>
      let p := l[k]!; let q := l[(k + 1) % n]!
      let x := h t k; let y := h t ((k + 1) % n)
      p.mix q (max 0 (min 1 (x / (x - y))))
    out := out.push (a, b, fun u t => (end_ on[0]! t).mix (end_ on[1]! t) u)
  return out

/-- Whether a plane of a body goes along itself all the time. -/
def Motion.keeps (m : Motion) (o z : Pt) (size : Float) : Bool :=
  let x := z.across.smul size; let y := z.cross x
  (Array.range 9).all fun i =>
    let t := i.real / 8
    let w := #[m.own t o, m.own t (o + x), m.own t (o + y)]
    w.all fun v => (v.dot z).abs < 1e-9 * (w.foldl (fun k v => max k v.len) 1e-300)

/-- Whether the sides of a sheet, or what it has of them, are straight and gone along evenly. -/
def Skin.straight (s : Skin) (size : Float) : Bool :=
  #[(0.37, 0.0), (0.37, 1), (0, 0.37), (1, 0.37)].all fun (u, v) =>
    let a := if v == 0 || v == 1 then s.at_ 0 v else s.at_ u 0; let b := if v == 0 || v == 1 then s.at_ 1 v else s.at_ u 1
    (s.at_ u v - a.mix b 0.37).len < 1e-9 * size

/-- What a body draws, by what it touches along: `walls`, with its flat faces' and its edges', which are found; and
the planes it touches, by a place and the way out, where they go along themselves. With `all`, `walls` has those of
its flat faces and its edges already. -/
def Motion.drawn (m : Motion) (body : Shape) (walls : Array Wall) (times : Nat := 2) (clear : Bool := false)
    (planes : Array (Pt × Pt) := #[]) (all : Bool := false) : Shape :=
  let skins := body.skins
  let spots := skins.flatMap fun s => #[(0.0, 0.0), (0, 1), (1, 0), (1, 1), (0.5, 0.5), (0, 0.5), (1, 0.5), (0.5, 0), (0.5, 1)].map fun (u, v) => s.at_ u v
  let lo := spots.foldl lower spots[0]!; let hi := spots.foldl upper spots[0]!
  let size := (hi - lo).len
  let corners := #[lo.x, hi.x].flatMap fun x => #[lo.y, hi.y].flatMap fun y => #[lo.z, hi.z].map fun z => (⟨x, y, z⟩ : Pt)
  let rate := 1.02 * ((Array.range 65).flatMap fun i => corners.map fun p => (m.way (i.real / 64) p).len).foldl max 1e-300
  let own := (if all then (#[] : Array Skin) else skins).flatMap fun s => match s.form with
    | .plane _ z =>
      if s.straight size && !m.keeps (s.at_ 0.5 0.5) z size then m.flats s z else #[]
    | _ => #[]
  -- (A flat one that keeps to its own plane draws a part of that.)
  let gone := (Array.range 33).flatMap fun i => corners.map (m.move (i.real / 32))
  let middle := (gone.foldl lower gone[0]! + gone.foldl upper gone[0]!).smul 0.5
  let planes := skins.filterMap (fun s => match s.form with | .plane _ z => some (s.at_ 0.5 0.5, z) | _ => none) ++ planes
  let covers := planes.foldl (init := (#[] : Array (Pt × Pt × Skin))) fun acc (o, z) =>
    if !m.keeps o z size || acc.any (fun (o', z', _) => (z.cross z').len < 1e-9 && ((o - o').dot z).abs < 1e-9 * size) then acc else
      let c := m.move 0.5 o; let w := (m.move 0.5 (o + z) - c).unit
      let x := (w.across.smul 0.8 + (w.cross w.across).smul 0.6)
      let far := 1.07 * gone.foldl (fun d p => max d (p - middle).len) 0
      let c := middle - w.smul ((middle - c).dot w)
      acc.push (o, z, flat (c + x.smul 0.0123) (x.smul far) ((w.cross x).smul far))
  let edges := if !all then outEdges body size else #[]
  let sheets := walls ++ (own ++ edges.map fun (e : Path) => (0, 1, fun u _ => e u)).flatMap fun ((a, b, f) : Float × Float × (Float → Float → Pt)) =>
    (Array.range times).map fun (k : Nat) => fun u v => let t := a + (b - a) * (k.real + v) / times.real; (f u t, t)
  -- (What is in such a plane draws a part of it, which is there.)
  let sheets := sheets.filter fun f => !covers.any fun (o, z, _) =>
    #[(0.0, 0.0), (0.31, 1.0), (0.64, 0.2), (1.0, 0.7)].all fun ((u, v) : Float × Float) => (((f u v).1 - o).dot z).abs < 1e-9 * size
  let sheets := (sheets.map fun f => Task.spawn fun _ =>
    netted (fun u v => let (p, t) := f u v; m.move t p) (size * held)).flatMap Task.get
  let put := fun (t : Float) => skins.map fun k => (⟨fun u v => m.move t (k.at_ u v), k.form.map (m.move t)⟩ : Skin)
  let ends := if clear then #[] else put 0 ++ put 1
  ⟨sheets ++ covers.map (·.2.2) ++ ends, fun p => least (fun t => body.side (m.back t p)) rate (max 256 (times * 256)), false⟩

/-- A number near one where a function is zero, of which only what it is past there is asked, over how far past that is:
what is left of the function when it is zero there for a reason of its own. -/
def over (g : Float → Float) (x0 x : Float) (up : Bool) : Float :=
  let h := if up then 1e-3 else -1e-3
  let d := (x - x0) / h
  if d ≥ 1 then g x / (x - x0) else
    -- (By the cubic through four places on that side.)
    let at_ := fun (k : Float) => g (x0 + k * h) / (k * h)
    let (a, b, c, e) := (d - 1, d - 2, d - 3, d - 4)
    at_ 1 * (b * c * e / -6) + at_ 2 * (a * c * e / 2) + at_ 3 * (a * b * e / -2) + at_ 4 * (a * b * c / 6)

/-- The first numbers of a sheet from its one end to its other between which a function is zero all along none, each
with whether it is so there. -/
def lying (g : Float → Float → Float) : Array (Float × Bool) := Id.run do
  let all := fun (u : Float) => (Array.range 9).all fun j => (g u ((j.real + 0.31) / 9.1)).abs < 1e-8
  let at_ := fun (i : Nat) => (i.real + 0.137) / 32.3
  let mut out := #[(0.0, all 0)]
  for i in [0:32] do
    let mut a := at_ i; let mut b := at_ (i + 1)
    let up : Bool := g a 0.3719 > 0
    if up == (g b 0.3719 > 0 : Bool) then continue
    for _ in [0:52] do
      let c := (a + b) / 2
      if up == (g c 0.3719 > 0 : Bool) then a := c else b := c
    let x := (a + b) / 2
    if x > 1e-6 && x < 1 - 1e-6 && all x then out := out.push (x, true)
  return out.push (1, all 1)

/-- Whether a function is zero all over: a sheet that goes along itself touches everywhere, along no line. -/
def zeroAll (g : Float → Float → Float) : Bool :=
  (Array.range 81).all fun i => (g ((i / 9).real / 8) ((i % 9).real / 8)).abs < 1e-9

/-- A sheet in parts, with the lines of its numbers along which a function is zero for their borders. -/
def Skin.parted (s : Skin) (g : Float → Float → Float) : Array Skin :=
  if zeroAll g then #[s] else
    let us := lying g; let vs := lying fun v u => g u v
    (Array.range (us.size - 1)).flatMap fun i => (Array.range (vs.size - 1)).map fun j =>
      let a := us[i]!.1; let b := us[i + 1]!.1; let c := vs[j]!.1; let d := vs[j + 1]!.1
      (⟨fun u v => s.at_ (a + (b - a) * u) (c + (d - c) * v), s.form⟩ : Skin)

/-- The curves on a sheet where a function is zero, also where some cross: the lines of either of its numbers it is
zero all along, and those between them of what is left when that is divided out. -/
def levels (s : Skin) (g : Float → Float → Float) : Array Path := Id.run do
  if zeroAll g then return #[]
  let us := lying g; let vs := lying fun v u => g u v
  let mut out := #[]
  for (u, is) in us do if is then out := out.push fun t => s.at_ u t
  for (v, is) in vs do if is then out := out.push fun t => s.at_ t v
  for i in [1:us.size] do for j in [1:vs.size] do
    let (a, isA) := us[i - 1]!; let (b, isB) := us[i]!; let (c, isC) := vs[j - 1]!; let (d, isD) := vs[j]!
    let part := fun (u v : Float) => (a + (b - a) * u, c + (d - c) * v)
    let g := if isA then fun u v => over (g · v) a u true else g
    let g := if isB then fun u v => over (g · v) b u false else g
    let g := if isC then fun u v => over (g u ·) c v true else g
    let g := if isD then fun u v => over (g u ·) d v false else g
    let cell : Skin := ⟨fun u v => let (u, v) := part u v; s.at_ u v, s.form⟩
    out := out ++ (level cell fun u v => let (u, v) := part u v; g u v).map fun f => fun t => let (u, v) := f t; cell.at_ u v
  return out

/-- A curve cut where something told by its number comes to nothing. -/
def Path.cutAt (f : Path) (g : Float → Float) (tol : Float) : Array Path := Id.run do
  let n := 64
  let l := (Array.range (n + 1)).map fun i => g (i.real / n.real)
  let mut cuts := #[0.0]
  for i in [1:n] do
    if l[i]! > l[i - 1]! || l[i]! > l[i + 1]! then continue
    let mut a := (i - 1).real / n.real; let mut b := (i + 1).real / n.real
    for _ in [0:90] do
      let x := a + (b - a) * 0.4; let y := a + (b - a) * 0.6
      if g x < g y then b := y else a := x
    let x := (a + b) / 2
    if g x < tol && x > cuts.back! + 1e-4 && x < 1 - 1e-4 then cuts := cuts.push x
  if cuts.size = 1 then return #[f]
  let all := cuts.push 1
  return (Array.range cuts.size).map fun i => fun t => f (all[i]! + (all[i + 1]! - all[i]!) * t)

/-- How the places of a body go at a moment, in its own directions. They go as one, so that changes evenly over the body: told
at one place, and by how much it is more for each step along x, y and z. -/
structure Going where
  o : Pt
  x : Pt
  y : Pt
  z : Pt

def Motion.going (m : Motion) (t size : Float) : Going :=
  let o := m.own t ⟨0, 0, 0⟩
  let more := fun (p : Pt) => (m.own t p - o).smul (1 / size)
  ⟨o, more ⟨size, 0, 0⟩, more ⟨0, size, 0⟩, more ⟨0, 0, size⟩⟩
def Going.at_ (g : Going) (p : Pt) : Pt := g.o + g.x.smul p.x + g.y.smul p.y + g.z.smul p.z

/-- What is square to a plain surface at a place, if it is told there: not on its own axis, as at the tip of a cone. -/
def Form.square (f : Form) (p : Pt) (size : Float) : Option Pt :=
  let off := fun (o z : Pt) => let w := p - o; (w - z.smul (w.dot z)).len > 1e-6 * size
  let told : Bool := match f with
    | .cone o z _ _ => off o z
    | .ring o z _ _ => off o z
    | _ => true
  if told then (f.normal p).map Pt.unit else none

/-- Whether a sheet on a plain surface has its way out as that has it all over, 1, or against it all over, -1; else 0. -/
def Skin.sense (s : Skin) (size : Float) : Float := Id.run do
  let at_ := fun (k : Nat) => max 1e-3 (min (1 - 1e-3) (k.real / 8))
  let mut one := true; let mut other := true
  for i in [0:81] do
    let (u, v) := (at_ (i / 9), at_ (i % 9))
    let some w := s.form.square (s.at_ u v) size | return 0
    let c := w.dot (s.normal u v).unit
    one := one && decide (c > 0.999); other := other && decide (c < -0.999)
    if !one && !other then return 0
  return if one then 1 else -1

/-- A part of a circle: its middle, the ways from there to where it begins and to a quarter turn on, as long as it is wide, and
how far round it goes. -/
structure Bow where
  c : Pt
  x : Pt
  y : Pt
  a : Float
deriving Inhabited

def Bow.at_ (g : Bow) (t : Float) : Pt := let t := g.a * t; g.c + g.x.smul t.cos + g.y.smul t.sin
def Bow.back (g : Bow) : Bow :=
  let (c, s) := (g.a.cos, g.a.sin)
  { g with x := g.x.smul c + g.y.smul s, y := g.x.smul s - g.y.smul c }

/-- A curve as a part of a circle, if it is that as near as `tol` at every place looked at. It goes round evenly then. -/
def Path.bow (f : Path) (tol : Float) : Option Bow := do
  let p := f 0
  let (c, z, _) ← circleOf p (f 0.3) (f 0.7) tol
  let x := p - c; let y := z.cross x
  let turn := fun (p : Pt) => let w := p - c; let t := Float.atan2 (w.dot y) (w.dot x); if t < 0 then t + 2 * pi else t
  let last := f 1
  let a := if (last - p).len < tol then 2 * pi else turn last
  let g : Bow := ⟨c, x, y, a⟩
  let l := (#[0.11, 0.3, 0.42, 0.5, 0.58, 0.7, 0.89] : Array Float).map f
  let at_ := #[0.0] ++ l.map turn ++ #[a]
  guard ((Array.range 8).all fun (i : Nat) => at_[i]! < at_[i + 1]!)
  guard ((l.push last).all fun (q : Pt) => (g.at_ (turn q / a) - q).len < tol)
  return g

/-- A curve held as either. (As a value: a curve told by cases would work out again which it is at each place asked.) -/
def drawnAt (g : Bow ⊕ Table) (t : Float) : Pt := match g with | .inl g => g.at_ t | .inr g => g.at_ t

/-- Two that go on from one another round one circle as one, no more than half way round it. -/
def Bow.joined (a b : Bow) (tol : Float) : Option Bow :=
  let all := a.a + b.a
  if all > pi * (1 + 1e-6) then none else
    #[a, a.back].findSome? fun (a : Bow) => #[b, b.back].findSome? fun (b : Bow) =>
      -- (Along the circle each ends as near as it was found to.)
      if (a.at_ 1 - b.at_ 0).len > 100 * tol || (a.at_ 0 - b.at_ 1).len < tol then none else
        Path.bow (fun (t : Float) => let t := t * all; if t ≤ a.a then a.at_ (t / a.a) else b.at_ ((t - a.a) / b.a)) tol

/-- Some curves with those that go on from one another round one circle made one, as `Bow.joined` has it. -/
def bowed (l : Array Path) (tol : Float) : Array Path := Id.run do
  let mut bows : Array Bow := #[]; let mut out : Array Path := #[]
  for f in l do
    match Path.bow f tol with
    | none => out := out.push f
    | some g =>
      let mut g := g
      for _ in [0:l.size] do
        let some (i, h) := (Array.range bows.size).findSome? fun (i : Nat) => (g.joined bows[i]! tol).map fun (h : Bow) => (i, h) | break
        g := h; bows := bows.eraseIdxIfInBounds i
      bows := bows.push g
  return out ++ bows.map fun (g : Bow) => g.at_

/-- A body carried along a way it sees as the same all the time: what it touches along is the same curves all the while.
Its sheets are parted along those of their lines that are such curves, for there what is drawn touches them, and one
another, and a border is found where two that only touch are not. With `few` what it touches along round one circle is one
curve, however many sheets of the body that is on. -/
def Motion.steady (m : Motion) (body : Shape) (clear : Bool := false) (times : Nat := 1) (few : Bool := false) : Shape :=
  let spots := body.skins.flatMap fun s => #[s.at_ 0 0, s.at_ 1 0, s.at_ 0 1, s.at_ 1 1, s.at_ 0.5 0.5]
  let size := (spots.foldl upper spots[0]! - spots.foldl lower spots[0]!).len
  let speed := spots.foldl (fun k p => max k (m.own 0 p).len) 1e-300
  let going := m.going 0 (spots.foldl (fun (k : Float) (p : Pt) => max k p.len) size)
  -- (Of a plain surface what is square to it is known at once, and is told which way it is out by `sense`.)
  let out := fun (sense : Float) (s : Skin) (u v : Float) =>
    let p := s.at_ u v
    let told : Option Pt := if sense == 0 then none else s.form.square p size
    let n : Pt := match told with
      | some w => w.smul sense
      | none => (s.normal u v).unit
    n.dot (going.at_ p) / speed
  let flat_ := fun (s : Skin) => match s.form with | .plane _ z => if s.straight size then some z else none | _ => none
  let parts : Array (Skin × Float) := (body.skins.map fun (s : Skin) => Task.spawn fun _ =>
    if (flat_ s).isSome then #[(s, 0.0)] else
      let sense := s.sense size
      (s.parted (out sense s)).map fun (part : Skin) => (part, sense)).flatMap Task.get
  let body : Shape := { body with skins := parts.map (·.1) }
  -- What the body goes on over, a little before and a little after, is within the solid at any time.
  let soon := min 0.5 (0.01 * size / speed)
  let inside := fun (f : Path) => (Array.range 17).all fun i =>
    let p := f ((i.real + 0.5) / 17)
    max (body.side (m.back soon (m.move 0 p))) (body.side (m.back 0 (m.move soon p))) < -1e-10 * size
  -- Each with the way out there.
  let curves := ((parts.map fun ((s, sense) : Skin × Float) => Task.spawn fun _ =>
    let found : Array (Path × Pt) := match flat_ s with
      | some z => if m.keeps (s.at_ 0.5 0.5) z size then #[] else (m.flats s z).map fun (_, _, f) => ((fun u => f u 0.5), z)
      | none => (levels s (out sense s)).filterMap fun f =>
        if (f 0.37 - f 0).len + (f 0.71 - f 0).len < 1e-7 * size then none else
          -- (Mostly it is a part of a circle, which is told by far fewer places.)
          let f := drawnAt (match Path.bow f (size * 1e-10) with
            | some g => .inl g
            | none => .inr (tabled f (size * 1e-12)))
          let (u, v) := s.foot (f 0.37) 0.5 0.5
          some (f, (s.normal u v).unit)
    found).flatMap Task.get).filter fun (f, _) => !inside f
  -- In a plane that goes along itself one draws a part once if it goes across itself all along, else it folds over what
  -- it drew, and the plane is taken.
  let over_ := fun ((f, z) : Path × Pt) =>
    let o := f 0.37
    let across := (Array.range 17).map fun i => let t := i.real / 16; (f.rate t).unit.dot (z.cross (going.at_ (f t))) / speed
    !(across.all (· > 1e-6) || across.all (· < -1e-6)) && m.keeps o z size &&
      #[0.0, 0.64, 1].all fun t => ((f t - o).dot z).abs < 1e-9 * size
  let planes := (curves.filter over_).map fun (f, z) => (f 0.37, z)
  -- Where one goes along itself, or stands still, what it draws turns back: cut there. All along, it draws nothing.
  let goes := fun (f : Path) (t : Float) => ((f.rate t).unit.cross (going.at_ (f t))).len / speed
  let cut := fun (f : Path) => (f.cutAt (goes f) 1e-7).filter fun f =>
    !inside f && (Array.range 9).any fun i => goes f ((i.real + 0.5) / 9) > 1e-7
  -- One that lies along another draws the same; and one on what another draws, where all comes back to where it began.
  let closed := spots.all fun p => (m.move 1 p - m.move 0 p).len < 1e-9 * size
  let same := fun (f g : Path) => f.within g (1e-8 * size) || closed &&
    let s : Skin := ⟨fun u v => m.move v (g u), .spline⟩; let cells := (s.grid 1e300).cells
    #[0.01, 0.29, 0.63, 0.99].all fun (t : Float) =>
      let p := m.move 0 (f t)
      let c := cells.foldl (fun c d => if (d.p - p).len < (c.p - p).len then d else c) cells[0]!
      let (u, v) := s.foot p c.u c.v
      (s.at_ u v - p).len < 1e-8 * size
  let lines := outEdges body size ++ (curves.filter (!over_ ·)).map (·.1)
  let lines := (if few then bowed lines (size * 1e-10) else lines).flatMap cut
  let lines := lines.foldl (init := (#[] : Array Path)) fun l f => if l.any (same f) then l else l.push f
  let walls : Array Wall := lines.flatMap fun f => (Array.range times).map fun k => fun u v => (f u, (k.real + v) / times.real)
  m.drawn body walls times clear planes true

end LeanKernel.Net
