/-
`kernel` builds every case; `kernel NAME …` those whose names hold one of the words given.
One line of JSON to a case: its measures in closed form and as decimals.
-/
import LeanKernel
open LeanKernel

def quote (s : String) : String := "\"" ++ (s.replace "\\" "\\\\").replace "\"" "\\\"" ++ "\""

def faceCount (f : String × Int) : String := quote f.1 ++ ": " ++ toString f.2

def told : Res Report → String
  | .error why => "\"status\": \"refused\", \"reason\": " ++ quote why
  | .ok r =>
    "\"status\": \"ok\", \"closed\": " ++ toString r.closed ++
    ", \"volume\": " ++ r.volume.enclose.decimal 20 ++ ", \"area\": " ++ (r.area.map (·.enclose.decimal 20)).getD "null" ++
    ", \"volume_exact\": " ++ quote (if r.near then "none" else toString r.volume) ++ ", \"area_exact\": " ++ quote (if r.near then "none" else (r.area.map toString).getD "none") ++
    ", \"faces\": {" ++ String.intercalate ", " (r.faces.map faceCount) ++
    "}, \"edges\": " ++ toString r.edges ++ ", \"vertices\": " ++ toString r.vertices

/-- `kernel step DIR …` writes each case's solid as STEP into a directory too. -/
def main (args : List String) : IO UInt32 := do
  let (dir, args) := match args with
    | "step" :: dir :: rest => (some dir, rest)
    | _ => (none, args)
  for (name, solid) in Cases.all do
    if !args.isEmpty && !args.any fun a => (name.splitOn a).length > 1 then continue
    let t0 ← IO.monoNanosNow
    let line := told (solid.bind Solid.report)
    let t1 ← if line.length > 0 then IO.monoNanosNow else pure 0
    IO.println ("{\"case\": " ++ quote name ++ ", " ++ line ++ ", \"ms\": " ++ toString ((t1 - t0) / 1000000) ++ "}")
    (← IO.getStdout).flush
    if let some dir := dir then
      match solid.bind (·.step name) with
      | .ok text => IO.FS.writeFile (dir ++ "/" ++ name.replace "/" "_" ++ ".step") text
      | .error why => IO.eprintln (name ++ ": " ++ why)
  return 0
