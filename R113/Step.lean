import Local
noncomputable section
namespace Support113
def ratio (j e : ℕ) : ℝ := (2:ℝ)^e / 3^j
def threshold (D : ℕ) : ℝ := (3:ℝ)^D / 2^36
lemma rp (j e : ℕ) : 0 < ratio j e := by unfold ratio; positivity
lemma tp (D : ℕ) : 0 < threshold D := by unfold threshold; positivity
lemma rstep (j e a : ℕ) : ratio (j+1) (e+a) = ratio j e * (2:ℝ)^a / 3 := by
  unfold ratio; rw [pow_add,pow_succ]; ring
def edge (x a y : ℕ) := unit x ∧ unit y ∧ 1 ≤ a ∧ a ≤ 24 ∧ 3*y+1=2^a*x
lemma ok_edge {x d i : ℕ} (hx : unit x) (h : i ∈ edges x d) :
    edge x (i+1) (down x (i+1)) ∧ debt d (i+1) ≤ 6 := by
  obtain ⟨hi,ht,hu,hc⟩ := Finset.mem_filter.mp h
  have := Finset.mem_range.mp hi
  have hp : 1 ≤ 2^(i+1)*x := Nat.mul_pos (by positivity) (by have := hx.1; omega)
  have he : 3*down x (i+1)+1 = 2^(i+1)*x := by unfold down; omega
  have ev : 2^(i+1)*x = 2*(2^i*x) := by ring
  exact ⟨⟨hx,⟨by omega,hu⟩,by omega,by omega,he⟩,hc⟩

inductive Walk : ℕ → ℕ → ℕ → ℕ → Prop
 | nil (x) : Walk x 0 0 x
 | more {x j e y a z} : Walk x j e y → edge y a z → Walk x (j+1) (e+a) z

lemma undo {x a y b z : ℕ} (e : edge x a z) (f : edge y b z) : x = y := by
  have le : ∀ {u v i j}, edge u i z → edge v j z → i ≤ j := by
    intro u v i j g h
    by_contra! bad
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ i by omega)
    have eq := g.2.2.2.2.symm.trans h.2.2.2.2
    rw [hk,show j+1+k=j+(k+1) by omega,pow_add,mul_assoc] at eq
    have aux := Nat.eq_of_mul_eq_mul_left (by positivity) eq
    rw [pow_succ,mul_comm (2^k),mul_assoc] at aux
    have := h.1.1
    omega
  have same := Nat.le_antisymm (le e f) (le f e)
  have eq := e.2.2.2.2.symm.trans f.2.2.2.2
  rw [same] at eq
  exact Nat.eq_of_mul_eq_mul_left (by positivity) eq

lemma Walk.unique {x j e z y f : ℕ} (h : Walk x j e z) (g : Walk y j f z) : x = y := by
  induction h generalizing y f with
  | nil => cases g; rfl
  | more h a ih =>
    cases g with
    | more g b =>
      cases undo a b
      exact ih g

lemma Walk.prepend {x a y j e z : ℕ} (g : Walk y j e z) (h : edge x a y) :
    Walk x (j+1) (a+e) z := by
  induction g with
  | nil => simpa using Walk.more (Walk.nil x) h
  | more g b ih => rw [← Nat.add_assoc]; exact Walk.more ih b

def slack (d : ℕ) : ℝ := 2^(6-d)
lemma slackStep {d a : ℕ} (hd : d ≤ 6) (ha : debt d a ≤ 6) :
    3 * slack (debt d a) + 1 ≤ (2:ℝ)^a * slack d := by
  have h : 6 - debt d a + 2 ≤ a + (6-d) := by unfold debt at *; omega
  unfold slack
  rw [← pow_add]
  have z := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) h
  rw [pow_add] at z
  have z' := one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := 6-debt d a)
  linarith

structure Inv (X D j e y d : ℕ) : Prop where
  live : unit y
  cap : d ≤ 6
  drift : 2*j ≤ e+d
  floor : ratio j e * X - y + slack d ≤ ratio j e * 64
  ceil : (y:ℝ) ≤ ratio j e * X
  small : ratio j e < threshold D * 2^24 / 3

lemma Inv.step {X D j e y d a z : ℕ} (v : Inv X D j e y d) (ht : ratio j e < threshold D)
    (b : edge y a z) (hc : debt d a ≤ 6) : Inv X D (j+1) (e+a) z (debt d a) := by
  have hr : (3:ℝ)*z+1=2^a*y := by exact_mod_cast b.2.2.2.2
  have hz : (0:ℝ) < 2^a := by positivity
  refine ⟨b.2.1,hc,by have := v.drift; unfold debt; omega,?_,?_,?_⟩
  · rw [rstep]
    linarith [mul_le_mul_of_nonneg_left v.floor hz.le,slackStep v.cap hc]
  · rw [rstep]
    linarith [mul_le_mul_of_nonneg_left v.ceil hz.le]
  · rw [rstep]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos ht
      (pow_le_pow_right₀ (by norm_num) b.2.2.2.1) (rp j e).le (by positivity)) (by norm_num)

lemma startInv {x D : ℕ} (hu : unit x) (hd : 23 ≤ D) : Inv x D 0 0 x 0 ∧ ratio 0 0 < threshold D := by
  have h : 1 < threshold D := by
    unfold threshold
    rw [lt_div_iff₀ (by positivity)]
    exact lt_of_lt_of_le (by norm_num : (1:ℝ)*2^36 < 3^23) (pow_le_pow_right₀ (by norm_num) hd)
  have h0 : ratio 0 0 = 1 := by simp [ratio]
  refine ⟨⟨hu,by decide,by decide,?_,?_,?_⟩,h0 ▸ h⟩
  · norm_num [h0,slack]
  · simp [h0]
  · rw [h0]; linarith

lemma stop {x D j e y d : ℕ} (v : Inv x D j e y d) (hj : j=4*D) :
    threshold D ≤ ratio j e := by
  have h : 2*j ≤ e+6 := by have := v.drift; have := v.cap; omega
  have hh : (3:ℝ)^D * 3^j ≤ 2^e * 2^36 := by
    rw [← pow_add, ← pow_add, hj,show D+4*D=5*D by omega,pow_mul]
    apply le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (3:ℝ)^5 ≤ 2^8) D)
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr hh
end Support113
