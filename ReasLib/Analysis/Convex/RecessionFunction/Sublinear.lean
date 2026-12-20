/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.RecessionFunction.Epigraph
public import ReasLib.Analysis.Convex.ConicEpigraph
public import ReasLib.Analysis.Convex.GammaZero

public import ReasLib.Analysis.Convex.Conjugate.DomainSupport
import ReasLib.Analysis.Convex.Conjugate.Homogeneity
/-!
# Sublinearity of recession functions

The recession function of a bottom-free extended-real function that is
Jensen convex on its nonempty effective domain is positively homogeneous
and subadditive. This follows from the convex cone structure of the
translation recession cone of its epigraph. The module also gives a
positive-homogeneity result for nonnegative closed convex coordinate
functions that vanish at the origin, using the support function of the
effective domain of the conjugate.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator
  Theory in Hilbert Spaces* (2017), Chapter 10.
* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 15.
-/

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

/-- The recession function of a nonnegative closed convex coordinate function that vanishes at
the origin is homogeneous under strictly positive real scaling. -/
theorem recessionFunctionEReal_posHom_of_nonneg_closedConvex_zero
    {n : ℕ} {f : (Fin n → ℝ) → EReal} (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_closed : ERealFunction.ClosedConvexFunction f) (hf0 : f 0 = 0) :
    PositivelyHomogeneous (recessionFunctionEReal f) := by
  have hp := properConvexFunctionOn_of_nonneg_closedConvex_zero hf_nonneg hf_closed hf0
  have hdual := proper_fenchelConjugate_of_proper n hp
  have hne : (effective_domain (ERealConvex.fenchelConjugate f)).Nonempty := by
    rw [← effectiveDomain_univ_eq_effective_domain]
    exact properConvexFunctionOn_effectiveDomain_nonempty hdual
  have hc : Convex ℝ (effective_domain (ERealConvex.fenchelConjugate f)) := by
    rw [← effectiveDomain_univ_eq_effective_domain]
    exact effectiveDomain_convex hdual.1
  rw [← ERealConvex.support_domain_conjugate_eq_recession f hp hf_closed]
  exact (SupportFunction.coordinate_closedProperConvex_posHom _ hne hc).2.2
