import G41Direct

/-! Operational comparison only. This file is not imported by the proof. -/
open Gap287.G41.Cells

def main : IO Unit := do
  let mut data := ByteArray.emptyWithCapacity (4*3653461)
  let mut labels := ""
  for a in signedRows do
    let key := String.intercalate "," (a.bins.reverse.map toString)
    labels := labels ++ key ++ "\t" ++ toString a.numerator ++ "\n"
    for i in List.finRange a.count do
      let b := a.level i
      data := (((data.push b.toUInt8).push (b/256).toUInt8).push
        (b/65536).toUInt8).push (b/16777216).toUInt8
  IO.FS.writeFile "/tmp/labels.txt" labels
  IO.FS.writeBinFile "/tmp/expanded.bin" data
