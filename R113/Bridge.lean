import Support
open Finset
namespace Support113

lemma chooseFirst (t b : ℕ) (ht : t%3 ≠ 0) :
    ∃ a : ℕ, b ≤ a ∧ a ≤ b+5 ∧ (2^a*t)%9=4 := by
  have z : (2^b*t)%3≠0 := by
    have nd : ¬ 3 ∣ t := by simpa [Nat.dvd_iff_mod_eq_zero] using ht
    have ne : ¬ 3 ∣ 2^b := by
      exact fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
    exact fun eq => (Nat.prime_three.dvd_mul.mp (Nat.dvd_of_mod_eq_zero eq)).elim ne nd
  have aux (y : ℕ) (h : y%3 ≠ 0) : ∃ r : ℕ, r ≤ 5 ∧ (2^r*y)%9=4 := by
    by_cases a : y%9=4
    · exact ⟨0,by decide,by simpa using a⟩
    by_cases c : y%9=2
    · exact ⟨1,by decide,by norm_num; omega⟩
    by_cases e : y%9=1
    · exact ⟨2,by decide,by norm_num; omega⟩
    by_cases f : y%9=5
    · exact ⟨3,by decide,by norm_num; omega⟩
    by_cases g : y%9=7
    · exact ⟨4,by decide,by norm_num; omega⟩
    exact ⟨5,by decide,by norm_num; omega⟩
  obtain ⟨r,hr,e⟩ := aux _ z
  exact ⟨r+b,by omega,by omega,by rw [pow_add,mul_assoc]; exact e⟩

lemma launch (t b : ℕ) (ht : t%3 ≠ 0) (hb : 0<b) :
    ∃ a x : ℕ, b ≤ a ∧ a ≤ b+5 ∧ 3*x+1=2^a*t ∧ x%3=1 ∧ unit x := by
  obtain ⟨a,ha,ub,h⟩ := chooseFirst t b ht
  have he : 2 ∣ 2^a*t := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  exact ⟨a,down t a,ha,ub,by unfold down; omega,by unfold down; omega,
    by unfold down; omega,by unfold down; omega⟩

theorem launchResult (c : Valid) {t b D : ℕ} (ht : t%3 ≠ 0) (hb : 0 < b)
    (hd : 23 ≤ D) :
    ∃ a x : ℕ, b ≤ a ∧ a ≤ b+5 ∧ 3*x+1=2^a*t ∧ x%3=1 ∧ unit x ∧ Result x D := by
  obtain ⟨a,x,ha,ub,e,z,u⟩ := launch t b ht hb
  exact ⟨a,x,ha,ub,e,z,u,support c u hd⟩

lemma specialize {x D : ℕ} (h : Result x D) (eq : D=2^167) :
    ∃ j E : ℕ, ∃ A : Finset ℕ, j ≤ 2^169+1 ∧ E < 2^171 ∧
      ((3:ℝ)^D)^alpha / 2^216 < A.card ∧
      ∀ u ∈ A, u < 3^D ∧ ∃ z : ℕ, z % 3^D = u ∧ Walk x j E (1+3*z) := by
  obtain ⟨j,E,A,hj,he,ha,hw⟩ := h
  have en : (2:ℝ)^49 * D = 2^216 := by
    rw [eq,Nat.cast_pow,Nat.cast_ofNat,← pow_add]
  rw [en] at ha
  exact ⟨j,E,A,by norm_num at eq ⊢; omega,by norm_num at eq ⊢; omega,ha,hw⟩
end Support113
