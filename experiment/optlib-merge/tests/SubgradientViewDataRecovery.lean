import ReasLib.Analysis.Convex.Subdifferential.Within.InnerProduct
import ReasLib.Analysis.Convex.Subdifferential.Within.Real
import experiment.«optlib-merge».tests.BanachDataRecovery
noncomputable section
open Set InnerProductSpace
namespace OptlibRecovery.SubgradientView
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def HasSubgradientAt (f : E → ℝ) (g x : E) : Prop :=
  ∀ y, f y ≥ f x + inner ℝ g (y-x)

def HasSubgradientWithinAt (f : E → ℝ) (g : E) (s : Set E) (x : E) : Prop :=
  ∀ y∈s, f y ≥ f x + inner ℝ g (y-x)

def SubderivAt (f : E → ℝ) (x : E) : Set E := {g | HasSubgradientAt f g x}

def SubderivWithinAt (f : E → ℝ) (s : Set E) (x : E) : Set E :=
  {g | HasSubgradientWithinAt f g s x}

theorem HasSubgradientAt_iff (f : E → ℝ) (g x : E) :
    HasSubgradientAt f g x ↔ g∈innerProductSubdifferentialAt f x := by
  rw [mem_innerProductSubdifferentialAt_iff,← subdifferentialWithinAt_univ]
  simp [HasSubgradientAt,mem_subdifferentialWithinAt,toDualMap_apply_apply]

theorem HasSubgradientWithinAt_iff (f : E → ℝ) (g : E) (s : Set E) (x : E) :
    HasSubgradientWithinAt f g s x ↔ g∈innerProductSubdifferentialWithinAt f s x := Iff.rfl

theorem SubderivAt_eq (f : E → ℝ) (x : E) :
    SubderivAt f x = innerProductSubdifferentialAt f x := by
  ext g
  exact HasSubgradientAt_iff f g x

theorem SubderivWithinAt_eq (f : E → ℝ) (s : Set E) (x : E) :
    SubderivWithinAt f s x = innerProductSubdifferentialWithinAt f s x := rfl
end OptlibRecovery.SubgradientView
