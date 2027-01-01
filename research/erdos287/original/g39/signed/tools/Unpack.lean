import Cache.Hashing
open Cache IO Hashing
def main : IO Unit := do
  CacheM.run do
    let memo ← getHashMemo ∅
    unless memo.hashMap.size == 9031 do throw <| IO.userError "manifest size changed"
    unpackCache memo.hashMap false
