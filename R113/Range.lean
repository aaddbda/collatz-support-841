import Check
namespace Support113
def Holds (s n : Nat) : Prop := ∀ x, s ≤ x → x < s+n → row x = true
theorem every_spec {p : Nat → Bool} {n} (h : every p n = true) :
    ∀ i, i < n → p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (every p n && p n) = true at h
    rw [Bool.and_eq_true] at h
    intro i hi
    by_cases e : i = n
    · exact e ▸ h.2
    exact ih h.1 i (by omega)
theorem build {s n : Nat} (h : block s n = true) : Holds s n := by
  intro x a b
  have z := every_spec (p := fun i => row (s+i)) (n := n) h (x-s) (by omega)
  simpa [Nat.add_sub_of_le a] using z
theorem join {s n m : Nat} (a : Holds s n) (b : Holds (s+n) m) : Holds s (n+m) := by
  intro x h k
  by_cases t : x < s+n
  · exact a x h t
  exact b x (by omega) (by omega)
end Support113
