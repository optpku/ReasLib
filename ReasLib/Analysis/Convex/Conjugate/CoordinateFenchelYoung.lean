/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.Envelope
public import ReasLib.Analysis.Convex.Conjugate.FenchelYoung
public import ReasLib.Analysis.Convex.Subdifferential.Inequality

/-!
# Fenchel–Young inequality in coordinates

The sum of a proper convex function and its Fenchel conjugate at primal and
dual points bounds their dot product above. Equality characterizes subgradient
membership under the dot-product identification with the algebraic dual. For a
closed proper convex function, exchanging the primal and dual points gives the
reciprocal subgradient relation for the conjugate.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 30.
-/

namespace ERealConvex

/-- For a proper convex function `g` on a finite real coordinate space, the dot product of
`x` and `xStar` is bounded above by `g x + fenchelConjugate g xStar`. Equality holds
exactly when `xStar` represents a subgradient at `x` under the dot-product identification
with the algebraic dual. -/
public theorem fenchelYoung_and_eq_iff_subgradient {n : ℕ}
    (g : (Fin n → ℝ) → EReal)
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g)
    (x xStar : Fin n → ℝ) :
    ((dotProduct x xStar : ℝ) : EReal) ≤ g x + fenchelConjugate g xStar ∧
      (g x + fenchelConjugate g xStar = ((dotProduct x xStar : ℝ) : EReal) ↔
        dotProductEquiv ℝ (Fin n) xStar ∈ subgradientInequalitySet g x) := by
  have hproper : IsProperExtendedRealFunction g := by
    refine ⟨fun z => hg.2.2 z (Set.mem_univ z), ?_⟩
    obtain ⟨z, r, hz⟩ := properConvexFunctionOn_exists_finite_point hg
    exact ⟨z, mem_effective_domain.mpr (by rw [hz]; exact EReal.coe_lt_top r)⟩
  rw [fenchelConjugate_eq_conjugate_function,
    subgradientInequalitySet_eq_subdifferential_of_nonempty_domain hproper.effective_domain_nonempty]
  rw [dotProduct_comm x xStar]
  exact ⟨_root_.fenchel_inequality g x (dotProductEquiv ℝ (Fin n) xStar) hproper,
    eq_comm.trans (pairing_eq_add_conjugate_iff_mem_subdifferential_of_proper
      g hproper x (dotProductEquiv ℝ (Fin n) xStar))⟩

/-- For a closed proper convex function `g` on a finite real coordinate space, `xStar`
is a subgradient of `g` at `x` exactly when `x` is a subgradient of its Fenchel conjugate
at `xStar`. Both coordinate vectors represent slopes by the dot product. -/
public theorem mem_subgradient_iff_mem_conjugate_subgradient {n : ℕ}
    (g : (Fin n → ℝ) → EReal) (hclosed : ERealFunction.ClosedConvexFunction g)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g)
    (x xStar : Fin n → ℝ) :
    dotProductEquiv ℝ (Fin n) xStar ∈ subgradientInequalitySet g x ↔
      dotProductEquiv ℝ (Fin n) x ∈ subgradientInequalitySet (fenchelConjugate g) xStar := by
  have hbiconj := fenchelConjugate_biconjugate_eq_of_closedConvex n g hclosed.2 hclosed.1
    (fun z => hproper.2.2 z (Set.mem_univ z))
  have hprimal := (fenchelYoung_and_eq_iff_subgradient g hproper x xStar).2
  have hdual := (fenchelYoung_and_eq_iff_subgradient (fenchelConjugate g)
    (proper_fenchelConjugate_of_proper n hproper) xStar x).2
  rw [hbiconj, add_comm (fenchelConjugate g xStar), dotProduct_comm xStar x] at hdual
  exact hprimal.symm.trans hdual

end ERealConvex
