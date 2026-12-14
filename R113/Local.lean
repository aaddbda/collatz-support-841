import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Range
import Mathlib.Combinatorics.Pigeonhole
open Finset
noncomputable section
namespace Support113
def alpha : ℝ := 841/1000
lemma apos : 0 ≤ alpha := by unfold alpha; norm_num

def unit (x : ℕ) := x % 2 = 1 ∧ x % 3 ≠ 0
def down (x a : ℕ) := (2^a*x-1)/3
def debt (d a : ℕ) := d+2-a
def label (x d : ℕ) : ℝ := (v (x%177147) d : ℝ)/100000000
def OK (x d a : ℕ) : Prop :=
  (2^a*x-1)%3 = 0 ∧ down x a % 3 ≠ 0 ∧ debt d a ≤ 6
instance (x d a) : Decidable (OK x d a) := by unfold OK; infer_instance
def edges (x d : ℕ) := (range 24).filter fun i => OK x d (i+1)
def Valid := Holds 0 531441

lemma terms (x d a : ℕ) : term x d a =
    if OK x d a then wt a * v (down x a %177147) (debt d a) else 0 := by
  have ht : Nat.shiftLeft x a = 2^a*x := (Nat.shiftLeft_eq x a).trans (Nat.mul_comm _ _)
  unfold term
  rw [ht]
  let t := 2^a*x-1
  change Bool.rec (motive := fun _ => ℕ) 0 _ (Nat.beq (t%3) 0 &&
    (Nat.ble 1 (down x a%3) && Nat.ble (debt d a) 6)) = _
  have z : (Nat.beq (t%3) 0 && (Nat.ble 1 (down x a%3) && Nat.ble (debt d a) 6)) = true ↔ OK x d a := by
    simp only [Bool.and_eq_true,Nat.ble_eq, Nat.beq_eq,OK,t]
    omega
  split
  · next h => rw [z.mpr h]; rfl
  · next h => rw [Bool.eq_false_iff.mpr (mt z.mp h)]

lemma total_sum (x d n : ℕ) : total x d n = ∑ i ∈ range n, term x d (i+1) := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [sum_range_succ,← ih]; rfl

lemma transport (x d a : ℕ) (hx : unit x) :
    term x d a = term (x%531441) d a := by
  have h0 : x%531441%3 ≠ 0 := by rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 531441)]; exact hx.2
  have h1 : 1 ≤ 2^a*x := Nat.mul_pos (by positivity) (by have := hx.2; omega)
  have h2 : 1 ≤ 2^a*(x%531441) := Nat.mul_pos (by positivity) (by omega)
  have hm : 2^a*x-1 ≡ 2^a*(x%531441)-1 [MOD 531441] :=
    Nat.ModEq.sub_right h1 h2 ((Nat.mod_modEq x 531441).symm.mul_left _)
  change (2^a*x-1)%531441 = (2^a*(x%531441)-1)%531441 at hm
  rw [terms,terms]
  unfold OK down
  have g : (2^a*x-1)%3 = (2^a*(x%531441)-1)%3 := by omega
  have f : (2^a*x-1)/3%3 = (2^a*(x%531441)-1)/3%3 := by omega
  have z : (2^a*x-1)/3%177147 = (2^a*(x%531441)-1)/3%177147 := by omega
  simp only [g,f,z]; rfl

lemma tested (cert : Valid) {x d : ℕ} (hx : unit x) (hd : d ≤ 6) :
    v (x%177147) d ≤ 100000000 ∧ 100000000 ≤ 300*v (x%177147) d ∧
    100000000*v (x%177147) d ≤ ∑ i ∈ edges x d, wt (i+1)*v (down x (i+1)%177147) (debt d (i+1)) := by
  have he := cert (x%531441) (by omega) (by omega)
  have hu : x%531441%3 ≠ 0 := by rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 531441)]; exact hx.2
  simp only [row,Bool.or_eq_true,Nat.beq_eq,hu,false_or] at he
  have t := every_spec he d (by omega)
  change (Nat.ble (v (x%531441%177147) d) 100000000 && Nat.ble 100000000 (300*v (x%531441%177147) d) && Nat.ble (100000000*v (x%531441%177147) d) (total (x%531441) d 24)) = true at t
  simp only [Bool.and_eq_true,Nat.ble_eq,Nat.mod_mod_of_dvd _ (by decide : 177147 ∣ 531441)] at t
  rw [total_sum] at t
  refine ⟨t.1.1,t.1.2,t.2.trans_eq ?_⟩
  rw [edges,sum_filter]
  exact sum_congr rfl fun i _ => (transport x d (i+1) hx).symm.trans (terms x d (i+1))

set_option maxRecDepth 8192 in
lemma weights : ∀ i : ℕ, i < 24 →
    wt (i+1)^1000 * 2^((i+1)*841) ≤ 100000000^1000 * 3^841 := by
  have h : every (fun i => Nat.ble (wt (i+1)^1000 * 2^((i+1)*841)) (100000000^1000 * 3^841)) 24 = true := by decide +kernel
  intro i hi
  exact Nat.ble_eq.mp (every_spec h i hi)

set_option maxRecDepth 4096 in
lemma lowerWeight (i : ℕ) (hi : i < 24) :
    (wt (i+1) : ℝ)/100000000 ≤ (3/(2:ℝ)^(i+1))^alpha := by
  have h := weights i hi
  have h' : (wt (i+1) : ℝ)^1000 * 2^((i+1)*841) ≤ (100000000:ℝ)^1000 * 3^841 := by exact_mod_cast h
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show 1000 ≠ (0:ℕ) by decide)).mp
  rw [← Real.rpow_mul_natCast (by positivity), show alpha * ((1000:ℕ):ℝ) = ((841:ℕ):ℝ) by unfold alpha; norm_num,
    Real.rpow_natCast,div_pow,div_pow,← pow_mul,div_le_div_iff₀ (by positivity) (by positivity),mul_comm ((3:ℝ)^841)]
  exact h'

lemma labelBounds (cert : Valid) {x d : ℕ} (hx : unit x) (hd : d ≤ 6) :
    1/300 ≤ label x d ∧ label x d ≤ 1 := by
  obtain ⟨a,b,_⟩ := tested cert hx hd
  unfold label
  constructor
  · rw [div_le_div_iff₀ (by norm_num) (by norm_num), one_mul,mul_comm]
    exact_mod_cast b
  · rw [div_le_iff₀ (by norm_num),one_mul]
    exact_mod_cast a

lemma dynamic (cert : Valid) {x d : ℕ} (hx : unit x) (hd : d ≤ 6) :
    label x d ≤ ∑ i ∈ edges x d, (3/(2:ℝ)^(i+1))^alpha * label (down x (i+1)) (debt d (i+1)) := by
  have ht := (tested cert hx hd).2.2
  calc
    _ ≤ ∑ i ∈ edges x d, ((wt (i+1):ℝ)/100000000) * label (down x (i+1)) (debt d (i+1)) := by
      unfold label
      simp_rw [div_mul_div_comm, div_eq_mul_inv, ← Finset.sum_mul]
      have hr := Nat.cast_le (α:=ℝ) |>.mpr ht
      push_cast at hr
      nlinarith
    _ ≤ _ := sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      (lowerWeight i (mem_range.mp (mem_filter.mp hi).1)) (by unfold label; positivity)
end Support113
