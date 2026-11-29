module

public import ReasLib.Analysis.Convex.RecessionFunction.Epigraph
public import ReasLib.Analysis.Convex.ConicEpigraph
public import ReasLib.Analysis.Convex.GammaZero

public section

universe u

namespace ERealFunction

section Linear

variable {H : Type u} [AddCommGroup H] [Module ℝ H]

/-- The recession function of a `]-∞,+∞]`-valued function that is Jensen convex on its
nonempty effective domain is positively homogeneous. -/
theorem recession_positivelyHomogeneous
    (f : H → Set.Ioi (⊥ : EReal)) (hconv : IsConvexOn f (effectiveDomain f)) :
    PositivelyHomogeneous (fun y : H ↦ (recession f hconv.nonempty y : EReal)) := by
  rw [positivelyHomogeneous_iff_isPositiveCone_realEpigraph,
    realEpigraph_recession_eq_translationRecessionCone f hconv.nonempty]
  exact Set.recessionCone_isCone hconv.convex_realEpigraph

/-- The recession function of a `]-∞,+∞]`-valued function that is Jensen convex on its
nonempty effective domain is sublinear. -/
theorem recession_sublinear
    (f : H → Set.Ioi (⊥ : EReal)) (hconv : IsConvexOn f (effectiveDomain f)) :
    Sublinear (fun y : H ↦ (recession f hconv.nonempty y : EReal)) := by
  apply (sublinear_iff_convex_epigraph_of_positivelyHomogeneous _
    (recession_positivelyHomogeneous f hconv)).2
  rw [realEpigraph_recession_eq_translationRecessionCone f hconv.nonempty]
  exact Set.recessionCone_convex hconv.convex_realEpigraph

end Linear

/-- The recession function of a function in `Γ₀(H)` is sublinear. -/
theorem recession_sublinear_of_mem_gammaZero
    {H : Type u} [TopologicalSpace H] [AddCommGroup H] [Module ℝ H]
    (f : H → Set.Ioi (⊥ : EReal)) (hf : f ∈ Γ₀(H)) :
    Sublinear (fun y : H ↦ (recession f hf.2.nonempty y : EReal)) :=
  recession_sublinear f hf.2

end ERealFunction
