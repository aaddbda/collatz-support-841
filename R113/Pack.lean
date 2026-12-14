import Lean
open Lean Elab Command
namespace Pack113
partial def split (a : Array Nat) (lo hi : Nat) (idx : Expr) : Expr :=
  if hi ≤ lo + 1 then mkRawNatLit a[lo]!
  else
    let m := (lo+hi)/2
    let b := mkApp2 (mkConst `Nat.ble) (mkRawNatLit m) idx
    mkApp4 (mkConst `Bool.rec [1]) (mkLambda `_ .default (mkConst `Bool) (mkConst `Nat))
       (split a lo m idx) (split a m hi idx) b
elab "encodeTable" : command => do
  let buf ← IO.FS.readBinFile "../R112/k11.bin"
  unless buf.size == 177147*7*4 do throwError "wrong table size"
  let mut a := #[]
  let mut u := 0
  for i in [:177147*7] do
    let mut v := 0
    for j in [:4] do v := v + ((buf[4*i+j]!).toNat <<< (8*j))
    if v ≥ 2^27 then throwError "too large"
    u := u + (v <<< (27*(i%1792)))
    if i%1792 == 1791 || i+1 == 177147*7 then
      a := a.push u
      u := 0
  let body := mkLambda `i .default (mkConst `Nat) (split a 0 a.size (.bvar 0))
  liftCoreM <| addDecl <| .defnDecl {name := `Support113.chunk, levelParams := [], type := .forallE `i (mkConst `Nat) (mkConst `Nat) .default, value := body, hints := .regular 1, safety := .safe}
end Pack113
