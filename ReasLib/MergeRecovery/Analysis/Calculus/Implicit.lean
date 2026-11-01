module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.NormNum
public import ReasLib.Analysis.Calculus.Implicit
public import ReasLib.Analysis.Calculus.PartialDeriv
public import ReasLib.Analysis.Normed.ScalarLinearMap
public import ReasLib.MergeRecovery.PrivateAccess

@[expose] public section


noncomputable section
open Set Filter Topology
/- ReasLib/MergeRecovery/Analysis/Calculus/Implicit.lean -/
#check (HasStrictFDerivAt.exists_curve_lift :
  ∀ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} {A : E →L[ℝ] F} {x : E},
    HasStrictFDerivAt f A x → A.range = ⊤ → ∀ v : E,
      ∃ γ : ℝ → E, γ 0 = x ∧ HasDerivAt γ v 0 ∧
        ∀ᶠ t : ℝ in 𝓝 0, f (γ t) = f x + t • A v)


end
