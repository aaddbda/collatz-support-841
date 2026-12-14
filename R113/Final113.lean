import Statements113
import Verified
namespace Support113

theorem support841 {x D : ℕ} (odd : x%2=1) (unit3 : x%3≠0) (depth : 23 ≤ D) :
    SupportAt x D := support checked ⟨odd,unit3⟩ depth

theorem project841 {x : ℕ} (odd : x%2=1) (unit3 : x%3≠0) :
    ProjectAt x (2^167) :=
  specialize (support checked ⟨odd,unit3⟩ (D:=2^167) (by decide)) rfl

theorem launch841 {t : ℕ} (ht : t%3≠0) : Launched t := toLaunch checked ht

#print SupportAt
#print ProjectAt
#print Launched
#print Walk
#print edge
#print axioms checked
#print axioms support841
#print axioms project841
#print axioms launch841
end Support113
