import Step
open Finset
noncomputable section
namespace Support113
abbrev Node := ℕ × ℕ × ℕ
def Good (X D : ℕ) (p : Node) : Prop :=
  (∃ d, Inv X D p.1 p.2.1 p.2.2 d) ∧ p.1 ≤ 4*D ∧ threshold D ≤ ratio p.1 p.2.1
def From (j e y : ℕ) (p : Node) : Prop :=
  ∃ i f, j+i=p.1 ∧ e+f=p.2.1 ∧ Walk y i f p.2.2
def mass (D j e y d : ℕ) : ℝ := (threshold D / ratio j e)^alpha * label y d

lemma massStep (c : Valid) {X D j e y d : ℕ} (v : Inv X D j e y d) :
    mass D j e y d ≤ ∑ i ∈ edges y d, mass D (j+1) (e+(i+1)) (down y (i+1)) (debt d (i+1)) := by
  unfold mass
  have ht := tp D
  have hr := rp j e
  apply le_trans (mul_le_mul_of_nonneg_left (dynamic c v.live v.cap)
    (show (0:ℝ) ≤ (threshold D/ratio j e)^alpha by positivity))
  rw [mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  rw [← mul_assoc,← Real.mul_rpow (by positivity) (by positivity),rstep]
  congr 2
  field_simp

lemma uniqueChild {y a b : ℕ} (hy : unit y) (h : down y a = down y b)
    (ha : edge y a (down y a)) (hb : edge y b (down y b)) : a=b := by
  have h1 := ha.2.2.2.2
  rw [h,hb.2.2.2.2] at h1
  have h2 := Nat.eq_of_mul_eq_mul_right (show 0 < y by have := hy.1; omega) h1
  exact (Nat.pow_right_injective (by decide : 2 ≤ 2) h2).symm

theorem tree (cert : Valid) {X D : ℕ} (fuel : ℕ) {j e y d : ℕ}
    (v : Inv X D j e y d) (hj : j+fuel=4*D) :
    ∃ A : Finset Node, mass D j e y d ≤ A.card ∧
      ∀ p ∈ A, Good X D p ∧ From j e y p := by
  classical
  induction fuel generalizing j e y d
  all_goals
    by_cases hs : threshold D ≤ ratio j e
    · refine ⟨{(j,e,y)}, ?_, ?_⟩
      · rw [card_singleton,Nat.cast_one]
        have l := (labelBounds cert v.live v.cap).2
        have t := Real.rpow_le_rpow (div_nonneg (tp D).le (rp j e).le)
          ((div_le_one (rp j e)).mpr hs) apos
        rw [Real.one_rpow] at t
        exact (mul_le_mul_of_nonneg_right t (show 0 ≤ label y d by unfold label; positivity)).trans (by simpa using l)
      · intro p hp
        rw [mem_singleton] at hp
        subst p
        exact ⟨⟨⟨d,v⟩,by dsimp; omega,hs⟩,0,0,rfl,rfl,Walk.nil _⟩
  · exact (hs (stop v (by omega))).elim
  · rename_i n ih
    have child (i : ℕ) (hi : i ∈ edges y d) :=
      ih (v.step (lt_of_not_ge hs) (ok_edge v.live hi).1 (ok_edge v.live hi).2) (by omega)
    choose! A sz mem using child
    refine ⟨(edges y d).biUnion A,?_,?_⟩
    · have hd : (↑(edges y d) : Set ℕ).PairwiseDisjoint A := by
        intro i hi k hk diff
        refine disjoint_left.mpr ?_
        intro p hp hq
        obtain ⟨r,f,hj1,_,w⟩ := (mem i hi p hp).2
        obtain ⟨s,g,hj2,_,u⟩ := (mem k hk p hq).2
        have : r=s := by omega
        subst s
        have hab := uniqueChild v.live (w.unique u) (ok_edge v.live hi).1 (ok_edge v.live hk).1
        exact diff (Nat.succ.inj hab)
      rw [card_biUnion hd, Nat.cast_sum]
      exact le_trans (massStep cert v) (sum_le_sum sz)
    · intro p hp
      obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
      obtain ⟨good,r,f,hj1,he,w⟩ := mem i hi p hp
      exact ⟨good,r+1,i+1+f,by omega,by omega,w.prepend (ok_edge v.live hi).1⟩
end Support113
