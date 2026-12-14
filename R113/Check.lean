import Table
namespace Support113
noncomputable section
def term (x d a : Nat) : Nat :=
  let t := Nat.sub (Nat.shiftLeft x a) 1
  let y := Nat.div t 3
  let j := Nat.sub (Nat.add d 2) a
  Bool.rec 0 (Nat.mul (wt a) (v (Nat.mod y 177147) j)) (Bool.and (Nat.beq (Nat.mod t 3) 0)
    (Bool.and (Nat.ble 1 (Nat.mod y 3)) (Nat.ble j 6)))
def total (x d : Nat) : Nat → Nat :=
  Nat.rec 0 fun a z => Nat.add z (term x d (Nat.succ a))
def test (x d : Nat) : Bool :=
  let u := v (Nat.mod x 177147) d
  (Nat.ble u 100000000 && Nat.ble 100000000 (Nat.mul 300 u) && Nat.ble (Nat.mul 100000000 u) (total x d 24))
def every (p : Nat → Bool) : Nat → Bool :=
  Nat.rec true fun n z => Bool.and z (p n)
def row (x : Nat) : Bool := Nat.beq (x%3) 0 || every (test x) 7
def block (s n : Nat) := every (fun i => row (s+i)) n
end
end Support113
