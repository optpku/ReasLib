import ReasLib.Analysis.Convex.Subdifferential.Within.Defs
import ReasLib.Analysis.Convex.Subdifferential.Within.Real
noncomputable section
open Set
namespace OptlibRecovery.Banach
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
def Banach_HasSubgradientAt (f : E → ℝ) (g : E →L[ℝ] ℝ) (x : E) : Prop :=
  ∀ y, f y ≥ f x + g (y - x)

def Banach_HasSubgradientWithinAt (f : E → ℝ) (g : E →L[ℝ] ℝ) (s : Set E) (x : E) : Prop :=
  ∀ y ∈ s, f y ≥ f x + g (y - x)

/-- Subderiv of functions --/
def Banach_SubderivAt (f : E → ℝ) (x : E) : Set (E →L[ℝ] ℝ) :=
  {g : E →L[ℝ] ℝ| Banach_HasSubgradientAt f g x}

def Banach_SubderivWithinAt (f : E → ℝ) (s : Set E) (x : E) : Set (E →L[ℝ] ℝ) :=
  {g : E →L[ℝ] ℝ| Banach_HasSubgradientWithinAt f g s x}

def Epi (f : E → ℝ) (s : Set E) : Set (E × ℝ) :=
  {p : E × ℝ | p.1 ∈ s ∧ f p.1 ≤ p.2}


theorem Banach_HasSubgradientAt_iff (f : E → ℝ) (g : E →L[ℝ] ℝ) (x : E) :
    Banach_HasSubgradientAt f g x ↔ g∈subdifferentialWithinAt f univ x := by
  simp [Banach_HasSubgradientAt,subdifferentialWithinAt]

theorem Banach_HasSubgradientWithinAt_iff (f : E → ℝ) (g : E →L[ℝ] ℝ) (s : Set E) (x : E) :
    Banach_HasSubgradientWithinAt f g s x ↔ g∈subdifferentialWithinAt f s x := Iff.rfl

theorem Banach_SubderivAt_eq (f : E → ℝ) (x : E) :
    Banach_SubderivAt f x = subdifferentialWithinAt f univ x := by
  ext g
  simp [Banach_SubderivAt,Banach_HasSubgradientAt,subdifferentialWithinAt]

theorem Banach_SubderivWithinAt_eq (f : E → ℝ) (s : Set E) (x : E) :
    Banach_SubderivWithinAt f s x = subdifferentialWithinAt f s x := rfl

theorem Epi_eq (f : E → ℝ) (s : Set E) :
    Epi f s = {p : E×ℝ | p.1∈s ∧ f p.1≤p.2} := rfl
end OptlibRecovery.Banach
