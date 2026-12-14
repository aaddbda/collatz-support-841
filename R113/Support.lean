import Entry
open Finset
noncomputable section
namespace Support113

def boxes (D : ℕ) := range (4*D+1) ×ˢ (range 24 ×ˢ range 7)

lemma grouping {X D : ℕ} {A : Finset Node} (ha : ∀ p ∈ A, Good X D p) :
    ∃ r ∈ boxes D, A.card ≤ (boxes D).card * (A.filter fun p => key p = r).card := by
  have hn : (boxes D).Nonempty := by
    refine ⟨(0,0,0),?_⟩
    simp [boxes]
  have h : Set.MapsTo key ↑A ↑(boxes D) := by
    intro p hp
    have g := ha p hp
    simp only [SetLike.mem_coe,boxes,mem_product,mem_range,key]
    exact ⟨Nat.lt_succ_of_le g.2.1,Nat.mod_lt _ (by decide),Nat.lt_succ_of_le (finishEdge g.live).2.1⟩
  obtain ⟨r,hr,mx⟩ := exists_max_image (boxes D) (fun u => (A.filter fun p => key p = u).card) hn
  refine ⟨r,hr,?_⟩
  calc
    _ = _ := card_eq_sum_card_fiberwise h
    _ ≤ ∑ _u ∈ boxes D, (A.filter fun p => key p = r).card := sum_le_sum mx
    _ = _ := by simp

lemma estimate {X D n : ℕ} (c : Valid) (hx : unit X) (hd : 23 ≤ D)
    (h : mass D 0 0 X 0 ≤ ((boxes D).card : ℝ)*n) :
    ((3:ℝ)^D)^alpha / (2^49 * D) < n := by
  have hn : 0 < (D:ℝ) := by exact_mod_cast (show 0<D by omega)
  have hl := (labelBounds c hx (show 0 ≤ 6 by decide)).1
  have pw : ((2:ℝ)^36)^alpha ≤ 2^31 := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2) 36 alpha,
        ← Real.rpow_natCast (2:ℝ) 31]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by unfold alpha; norm_num)
  have hh : ((3:ℝ)^D)^alpha / 2^31 * (1/300) ≤ ((boxes D).card:ℝ)*n := by
    refine le_trans ?_ h
    simp only [mass,ratio,pow_zero,div_one,threshold,Real.div_rpow (by positivity : (0:ℝ)≤3^D) (by positivity : (0:ℝ)≤2^36)]
    exact mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity) pw) hl
      (by norm_num) (by positivity)
  have hp : (0:ℝ) < n := by
    have hpos : (0:ℝ) < ((boxes D).card:ℝ)*n := lt_of_lt_of_le (by positivity) hh
    by_contra! hz
    exact (not_le_of_gt hpos) (mul_nonpos_of_nonneg_of_nonpos (by positivity) hz)
  have m : ((boxes D).card:ℝ) ≤ 840*D := by
    simp only [boxes,card_product,card_range]
    push_cast
    linarith [show (23:ℝ)≤D by exact_mod_cast hd]
  rw [div_lt_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right m hp.le, mul_pos hn hp]

def Result (x D : ℕ) : Prop :=
  ∃ j E : ℕ, ∃ A : Finset ℕ,
    j ≤ 4*D+1 ∧ E < 11*D ∧
    ((3:ℝ)^D)^alpha / (2^49 * D) < A.card ∧
    ∀ u ∈ A, u < 3^D ∧ ∃ z : ℕ, z % 3^D = u ∧ Walk x j E (1+3*z)

theorem support (cert : Valid) {x D : ℕ} (hx : unit x) (hd : 23 ≤ D) :
    Result x D := by
  obtain ⟨A,hs,ha⟩ := tree cert (4*D) (startInv hx hd).1 (by omega)
  obtain ⟨r,_,hr⟩ := grouping (A:=A) (fun p hp => (ha p hp).1)
  let B := A.filter fun p => key p = r
  have small : ((3:ℝ)^D)^alpha / (2^49 * D) < B.card :=
    estimate cert hx hd (hs.trans (by exact_mod_cast hr))
  obtain ⟨p,hp⟩ : B.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro e
    rw [e,card_empty,Nat.cast_zero] at small
    exact (not_lt_of_ge (show 0 ≤ ((3:ℝ)^D)^alpha / (2^49 * D) by positivity)) small
  have g := (ha p (mem_filter.mp hp).1).1
  refine ⟨p.1+1,p.2.1+adj p.2.2,B.image (entry D),Nat.succ_le_succ g.2.1,?_,?_,?_⟩
  · have := g.endCap
    have := (finishEdge g.live).2.1
    omega
  · rw [card_image_of_injOn]
    · exact small
    intro i hi j hj h
    exact separate (ha i (mem_filter.mp hi).1).1 (ha j (mem_filter.mp hj).1).1
      ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) h
  · intro u hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
    obtain ⟨g',i,f,hi,hf,w⟩ := ha b (mem_filter.mp hb).1
    have k := (mem_filter.mp hp).2.trans (mem_filter.mp hb).2.symm
    have hj : p.1=b.1 := (congrArg (fun t : Node => t.1) k : (key p).1=(key b).1)
    have he := Nat.le_antisymm (clocks g g' k) (clocks g' g k.symm)
    have hz : adj p.2.2 = adj b.2.2 := congrArg (fun t => t.2.2) k
    refine ⟨Nat.mod_lt _ (by positivity),output b.2.2,rfl,?_⟩
    rw [hz,show p.1=i by omega,show p.2.1=f by omega]
    exact Walk.more w (finishEdge g'.live).2.2.2
#print axioms support
end Support113
