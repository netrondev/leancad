/-
A sheet as one spline whose knots are each there once.

Sheets are worked with in patches, each a polynomial that follows its part of one smooth function of two numbers. What is written
of a whole one is a spline through that function itself: as smooth as its degree lets it be, with its knots as close as it
takes to follow the function and no closer. It goes through as many places as it has points, each place by the middle of the
knots its point goes by (`stations`), so that one way its points are the solution of equations with but a few numbers to each
beside the next: no row of them has to be changed for another (the matrix is totally positive), and they are as good as the places.
-/
import LeanKernel.Knit
namespace LeanKernel.Net
open scoped FloatConst

/-- The degree. (At so near a tolerance as sheets are held to, a lower one takes twice the points, and a higher one saves few.) -/
def woof : Nat := 7

/-- Knots, with those at the ends as often as the degree and once more. -/
def clampedTo (ks : Array Float) : Array Float := Array.replicate woof ks[0]! ++ ks ++ Array.replicate woof ks.back!

/-- The number of the place for each point. -/
def stations (ks : Array Float) : Array Float :=
  let t := clampedTo ks; let n := ks.size + woof - 1
  (Array.range n).map fun (i : Nat) =>
    if i = 0 then ks[0]! else if i + 1 = n then ks.back! else
      (Array.range woof).foldl (fun (m : Float) (j : Nat) => m + t[i + j + 1]!) 0 / woof.real

/-- The first of the points that a place between two knots has to do with, and how much of each it has. -/
def portioned (ks t : Array Float) (x : Float) : Nat × Array Float :=
  let i := ((List.range (ks.size - 2)).find? fun (i : Nat) => x < ks[i + 1]!).getD (ks.size - 2)
  let k := i + woof
  (i, (List.range woof).foldl (init := #[1.0]) fun (w : Array Float) (e : Nat) =>
    let p := e + 1
    (Array.range (p + 1)).map fun (j : Nat) =>
      let i := k + j - p
      (if j = 0 then 0.0 else (x - t[i]!) / (t[i + p]! - t[i]!) * w[j - 1]!) +
      (if j = p then 0.0 else (t[i + p + 1]! - x) / (t[i + p + 1]! - t[i + 1]!) * w[j]!))

/-- The row at a place, of a spline whose points are rows. -/
def rowAt (points : Array (Array Pt)) (at_ : Nat × Array Float) : Array Pt :=
  let (i, w) := at_
  (Array.range (points[0]!).size).map fun (c : Nat) =>
    (Array.range w.size).foldl (init := (⟨0, 0, 0⟩ : Pt)) fun (p : Pt) (j : Nat) => p + ((points[i + j]!)[c]!).smul w[j]!

/-- The points, in rows, of the spline through a row of places at each station. -/
def strung (ks : Array Float) (places : Array (Array Pt)) : Array (Array Pt) := Id.run do
  let n := places.size; let t := clampedTo ks; let xs := stations ks
  -- (A row of the equations has no number further than the degree from the middle one, which is at `woof` of its `wide`.)
  let wide := 2 * woof + 1
  let mut a : Array Float := Array.replicate (n * wide) 0.0
  for i in [0:n] do
    let (k, w) := portioned ks t xs[i]!
    for j in [0:w.size] do a := a.set! (i * wide + (k + j + woof - i)) w[j]!
  let mut x := places
  for c in [0:n] do
    let from_ := x[c]!
    for r in [c + 1:min n (c + woof + 1)] do
      let f := a[r * wide + (c + woof - r)]! / a[c * wide + woof]!
      if f == 0 then continue
      for j in [c:min n (c + woof + 1)] do
        a := a.set! (r * wide + (j + woof - r)) (a[r * wide + (j + woof - r)]! - f * a[c * wide + (j + woof - c)]!)
      x := x.modify r fun (l : Array Pt) => l.zipWith (fun (p q : Pt) => p - q.smul f) from_
  for b in [0:n] do
    let c := n - 1 - b
    let mut l := x[c]!
    for j in [c + 1:min n (c + woof + 1)] do
      let f := a[c * wide + (j + woof - c)]!
      l := l.zipWith (fun (p q : Pt) => p - q.smul f) x[j]!
    x := x.set! c (l.map fun (p : Pt) => p.smul (1 / a[c * wide + woof]!))
  return x

/-- How far apart two rows of places are, at most. -/
def apartBy (a b : Array Pt) : Float := (a.zip b).foldl (fun (m : Float) ((p, q) : Pt × Pt) => max m (p - q).len) 0

/-- The knots for a spline through a row of places that goes with a number, from `a` to `b`: those between two are halved
until it follows there, with none more than twice as far apart as those beside them. None if that takes over `most`. -/
def knotted (f : Float → Array Pt) (a b tol : Float) (most : Nat := 320) : Option (Array Float) := Id.run do
  let mut ks : Array Float := #[a, (a + b) / 2, b]
  for _ in [0:64] do
    let on := ks; let t := clampedTo on
    let points := strung on ((stations on).map f)
    let off := (Array.range (on.size - 1)).map fun (i : Nat) => (#[0.08, 0.3, 0.5, 0.7, 0.92] : Array Float).foldl (init := 0.0) fun (m : Float) (s : Float) =>
      let x := on[i]! + (on[i + 1]! - on[i]!) * s
      max m (apartBy (rowAt points (portioned on t x)) (f x))
    let worst := off.foldl max 0
    if worst < tol then return some on
    -- (Not yet those that are off by what others are: that goes out from where it is the worst.)
    let mut halve : Array Bool := off.map fun (e : Float) => decide (e > max tol (0.02 * worst))
    for _ in [0:12] do
      let now := halve
      let long := fun (i : Nat) => (on[i + 1]! - on[i]!) * (if now[i]! then 0.5 else 1.0)
      let more := (Array.range now.size).map fun (i : Nat) =>
        now[i]! || (i > 0 && long i > 2.01 * long (i - 1)) || (i + 1 < now.size && long i > 2.01 * long (i + 1))
      halve := more
      if more == now then break
    let cut := halve
    ks := (Array.range (on.size - 1)).foldl (init := #[on[0]!]) fun (l : Array Float) (i : Nat) =>
      if cut[i]! then (l.push ((on[i]! + on[i + 1]!) / 2)).push on[i + 1]! else l.push on[i + 1]!
    if ks.size > most then return none
  return none

/-- A sheet between two numbers each way as one such spline, that follows it to within `tol`; none if that takes too many points.
Its knots each way are those that some lines of the sheet that way ask for, and more lines where it is still off. -/
def woven (f : Float → Float → Pt) (u v : Float × Float) (tol : Float) : Option Knitted := Id.run do
  let lines := fun ((a, b) : Float × Float) => (Array.range 9).map fun (i : Nat) => a + (b - a) * node 8 i
  let mut us := lines u; let mut vs := lines v
  for _ in [0:12] do
    let (us', vs') := (us, vs)
    let one := Task.spawn fun _ => knotted (fun (x : Float) => vs'.map fun (y : Float) => f x y) u.1 u.2 (tol / 2)
    let some kv := knotted (fun (y : Float) => us'.map fun (x : Float) => f x y) v.1 v.2 (tol / 2) | return none
    let some ku := one.get | return none
    let ys := stations kv
    let rows := ((stations ku).map fun (x : Float) => Task.spawn fun _ => ys.map fun (y : Float) => f x y).map Task.get
    let rows := strung ku rows
    let net := strung kv ((Array.range ys.size).map fun (j : Nat) => rows.map fun (l : Array Pt) => l[j]!)
    -- Looked at once between each two knots both ways, at places spread over all that is between them.
    let tv := clampedTo kv; let tu := clampedTo ku
    let (far, x, y) := ((Array.range (kv.size - 1)).map fun (j : Nat) => Task.spawn fun _ =>
      (Array.range (ku.size - 1)).foldl (init := ((0.0, 0.0, 0.0) : Float × Float × Float)) fun (m : Float × Float × Float) (i : Nat) =>
        let spread := fun (k : Nat) => 0.1 + 0.2 * (k % 5).real
        let x := ku[i]! + (ku[i + 1]! - ku[i]!) * spread (i + 2 * j); let y := kv[j]! + (kv[j + 1]! - kv[j]!) * spread (2 * i + j)
        let (r, w) := portioned kv tv y; let (c, z) := portioned ku tu x
        let p := (Array.range w.size).foldl (init := (⟨0, 0, 0⟩ : Pt)) fun (p : Pt) (k : Nat) =>
          let l := net[r + k]!
          p + ((Array.range z.size).foldl (init := (⟨0, 0, 0⟩ : Pt)) fun (q : Pt) (h : Nat) => q + (l[c + h]!).smul z[h]!).smul w[k]!
        let d := (p - f x y).len
        if d > m.1 then (d, x, y) else m).foldl (init := ((0.0, 0.0, 0.0) : Float × Float × Float)) fun (m : Float × Float × Float) (t : Task (Float × Float × Float)) => if t.get.1 > m.1 then t.get else m
    if far < tol then
      let once := fun (ks : Array Float) => (Array.range ks.size).map fun (i : Nat) => if i = 0 || i + 1 = ks.size then woof + 1 else 1
      return some ⟨woof, woof, once ku, once kv, ku, kv, (Array.range (net[0]!).size).map fun (i : Nat) => net.map fun (l : Array Pt) => l[i]!⟩
    us := us.push x; vs := vs.push y
  return none

end LeanKernel.Net
