import Cache.Hashing
open Cache IO Hashing
def main (_args : List String) : IO Unit := do
  CacheM.run do
    let memo ← getHashMemo ∅
    for (mod, h) in memo.hashMap.toList do
      let dep := String.intercalate " " ((memo.depsMap[mod]?.getD #[]).toList.map toString)
      IO.println s!"{h.asLTar} {mod} {dep}"
