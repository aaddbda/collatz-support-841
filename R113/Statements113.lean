import Bridge
open Finset
namespace Support113
/-- A statement independent of the implementation of the stopping tree. -/
def SupportAt (x D : ℕ) : Prop :=
  ∃ j E : ℕ, ∃ A : Finset ℕ, j ≤ 4*D+1 ∧ E < 11*D ∧
    ((3:ℝ)^D)^((841:ℝ)/1000) / (2^49 * D) < A.card ∧
    ∀ u ∈ A, u < 3^D ∧ ∃ z : ℕ, z % 3^D = u ∧ Walk x j E (1+3*z)

def ProjectAt (x D : ℕ) : Prop :=
  ∃ j E : ℕ, ∃ A : Finset ℕ, j ≤ 2^169+1 ∧ E < 2^171 ∧
    ((3:ℝ)^D)^((841:ℝ)/1000) / 2^216 < A.card ∧
    ∀ u ∈ A, u < 3^D ∧ ∃ z : ℕ, z % 3^D = u ∧ Walk x j E (1+3*z)

/-- The first inverse step is outside the 24-letter alphabet.
    Its cost and the post-launch cost together fit below 2^350. -/
def Launched (t : ℕ) : Prop :=
  let H : ℕ := (2^350-66195)/4
  ∃ a x : ℕ, 66190+3*H ≤ a ∧ a ≤ 66195+3*H ∧ 3*x+1=2^a*t ∧
    x%2=1 ∧ x%3=1 ∧ a+2^171 < 2^350 ∧ ProjectAt x (2^167)

theorem toLaunch (c : Valid) {t : ℕ} (ht : t%3 ≠ 0) : Launched t := by
  let H : ℕ := (2^350-66195)/4
  obtain ⟨a,x,ha,hb,he,hx,hu,g⟩ := launchResult (D:=2^167) (b:=66190+3*H)
    c ht (by omega) (by decide)
  have hc : 66190+3*H+5+2^171 < 2^350 := by decide +kernel
  exact ⟨a,x,ha,by omega,he,hu.1,hx,by omega,specialize g rfl⟩
#print axioms toLaunch
end Support113
