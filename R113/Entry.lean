import Tree
open Finset
noncomputable section
namespace Support113

def adj (y : ℕ) := if y%9 = 1 then 2 else if y%9 = 2 then 1 else
  if y%9 = 4 then 6 else if y%9 = 5 then 3 else if y%9 = 7 then 4 else 5

def output (y : ℕ) := (2^adj y*y-4)/9
lemma finishEdge {y : ℕ} (hy : unit y) :
    1 ≤ adj y ∧ adj y ≤ 6 ∧ 2^adj y*y = 9*output y+4 ∧
      edge y (adj y) (1+3*output y) := by
  have : 1 ≤ adj y ∧ adj y ≤ 6 ∧ 2^adj y*y = 9*output y+4 ∧ (1+3*output y)%2=1 := by
    have := hy.2
    unfold output adj
    split_ifs <;> norm_num <;> omega
  obtain ⟨p,q,r,t⟩ := this
  exact ⟨p,q,r,hy,⟨t,by omega⟩,p,by omega,by omega⟩

lemma Good.endCap {X D : ℕ} {p : Node} (h : Good X D p) : p.2.1 < 10*D := by
  obtain ⟨⟨d,v⟩,hj,_⟩ := h
  have a := v.small
  unfold ratio threshold at a
  rw [div_lt_iff₀ (by positivity)] at a
  have b : (3:ℝ)^D * 3^p.1 ≤ 2^(10*D) := by
    rw [← pow_add]
    have e := pow_le_pow_right₀ (show (1:ℝ) ≤ 3 by norm_num) (show D+p.1 ≤ 5*D by omega)
    apply e.trans
    rw [show 10*D=2*(5*D) by omega,pow_mul (2:ℝ) 2 (5*D)]
    exact pow_le_pow_left₀ (show (0:ℝ) ≤ 3 by norm_num) (show (3:ℝ) ≤ 2^2 by norm_num) (5*D)
  have hlt : (2:ℝ)^p.2.1 < 2^(10*D) := by
    linarith [show (0:ℝ)<3^D*3^p.1 by positivity]
  exact (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp hlt

def key (p : Node) := (p.1,p.2.1%24,adj p.2.2)
def entry (D : ℕ) (p : Node) := output p.2.2 % 3^D
lemma Good.live {X D : ℕ} {p : Node} (h : Good X D p) : unit p.2.2 := by
  obtain ⟨_,v⟩ := h.1
  exact v.live

lemma clocks {X D : ℕ} {p q : Node} (a : Good X D p) (b : Good X D q)
    (k : key p = key q) : p.2.1 ≤ q.2.1 := by
  obtain ⟨hj,he,_⟩ := (show p.1=q.1 ∧ p.2.1%24=q.2.1%24 ∧ adj p.2.2=adj q.2.2 by
    simpa [key] using k)
  by_contra! bad
  have cmp : q.2.1 + 24 ≤ p.2.1 := by omega
  have pow := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) cmp
  rw [pow_add] at pow
  have z : ratio q.1 q.2.1 * 2^24 ≤ ratio p.1 p.2.1 := by
    unfold ratio
    rw [hj,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right pow (by positivity)
  obtain ⟨_,v⟩ := a.1
  linarith [v.small,b.2.2,tp D]

lemma near {X D : ℕ} {p q : Node} (a : Good X D p) (b : Good X D q)
    (k : key p = key q) : output p.2.2 < output q.2.2 + 3^D := by
  have hj : p.1=q.1 := (congrArg (fun t : Node => t.1) k : (key p).1=(key q).1)
  have ha : adj p.2.2 = adj q.2.2 := congrArg (fun t => t.2.2) k
  have he := Nat.le_antisymm (clocks a b k) (clocks b a k.symm)
  have hi := (finishEdge a.live).2.2.1
  have lo := (finishEdge b.live).2.2.1
  rw [ha] at hi
  obtain ⟨d,v⟩ := a.1
  obtain ⟨f,u⟩ := b.1
  have le := v.ceil
  rw [hj,he] at le
  have gap : (p.2.2:ℝ)-q.2.2 ≤ ratio q.1 q.2.1 * 64 := by
    linarith [u.floor,show (0:ℝ) ≤ slack f by unfold slack; positivity]
  have h64 : (2:ℝ)^adj q.2.2 ≤ 64 :=
    pow_le_pow_right₀ (by norm_num) (finishEdge b.live).2.1 |>.trans (by norm_num)
  have bd := mul_le_mul_of_nonneg_left gap (show (0:ℝ) ≤ 2^adj q.2.2 by positivity)
  have hh := mul_le_mul_of_nonneg_right h64 (show 0 ≤ ratio q.1 q.2.1*64 by have := rp q.1 q.2.1; positivity)
  have z := u.small
  unfold threshold at z
  have e1 : (2:ℝ)^adj q.2.2 * p.2.2 = 9*output p.2.2+4 := by exact_mod_cast hi
  have e2 : (2:ℝ)^adj q.2.2 * q.2.2 = 9*output q.2.2+4 := by exact_mod_cast lo
  have h : (output p.2.2:ℝ) < output q.2.2 + (3:ℝ)^D := by
    linarith [show (0:ℝ)<3^D by positivity]
  exact_mod_cast h

lemma separate {X D : ℕ} {p q : Node} (a : Good X D p) (b : Good X D q)
    (k : key p = key q) (e : entry D p = entry D q) : p=q := by
  have hm : output p.2.2 ≡ output q.2.2 [MOD 3^D] := e
  have h := Nat.le_antisymm (hm.le_of_lt_add (near a b k)) (hm.symm.le_of_lt_add (near b a k.symm))
  have eq := (finishEdge a.live).2.2.2
  rw [h] at eq
  exact Prod.ext ((congrArg (fun t : Node => t.1) k : (key p).1=(key q).1)) (Prod.ext (Nat.le_antisymm (clocks a b k) (clocks b a k.symm))
    (undo eq (finishEdge b.live).2.2.2))
end Support113
