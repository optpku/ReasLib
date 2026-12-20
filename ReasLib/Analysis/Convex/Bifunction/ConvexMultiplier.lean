/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.Domain
public import ReasLib.Analysis.Convex.Bifunction.PerturbationMultiplier
public import ReasLib.Analysis.Convex.IntrinsicInterior.Euclidean
public import ReasLib.Analysis.Convex.Subdifferential.RelativeInteriorSupport
import ReasLib.Analysis.Convex.PartialInfimum
import ReasLib.Analysis.Convex.SubdifferentialExistence

/-!
# Supporting multipliers for convex programs

The effective domain of the marginal obtained by taking the infimum
over decision variables is the primal domain of the bifunction. For
a jointly convex bifunction with a finite marginal value at zero,
relative interior of the primal domain at zero guarantees a supporting
multiplier. Ordinary interior suffices as well.

The supporting multipliers are the negatives of the marginal's
subgradients at zero. The upper directional derivative there is the
support of the multiplier set in the opposite direction, equivalently
the negative infimum of the multiplier pairings.
-/

public section

namespace Bifunction

variable {m n : ℕ} {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal}

/-- The finite-above marginal domain is the projection of the finite-above graph domain. -/
theorem marginalDomain_eq :
    effectiveDomain Set.univ (marginalValue F) = primalDom F := by
  ext u
  simp only [effectiveDomain_eq, Set.mem_ofPred_eq, Set.mem_univ, true_and, marginalValue, primalDom]
  change (⨅ x, F u x) < ⊤ ↔ ∃ x, F u x ≠ ⊤
  simp [lt_top_iff_ne_top, iInf_eq_top]

/-- If zero lies in the relative interior or the ordinary interior of the
primal domain, it lies in the relative interior of the marginal effective domain. -/
theorem zero_mem_ri_marginalDomain (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (h : (0 : Fin m → ℝ) ∈ euclideanRelativeInterior_fin m (primalDom F) ∨
      (0 : Fin m → ℝ) ∈ interior (primalDom F)) :
    (0 : Fin m → ℝ) ∈ euclideanRelativeInterior_fin m
      (effectiveDomain Set.univ (marginalValue F)) := by
  rw [marginalDomain_eq]
  rcases h with h | h
  · exact h
  · rw [euclideanRelativeInterior_fin_eq_intrinsicInterior]
    exact interior_subset_intrinsicInterior h

/-- A finite marginal at zero has a supporting slope when the bifunction is
jointly Jensen-convex and zero lies in the relative interior of the marginal domain. -/
theorem marginalSlopeSet_nonempty_at_zero (hF : is_convex_function (Function.uncurry F))
    (hfin : marginalValue F 0 ≠ ⊤ ∧ marginalValue F 0 ≠ ⊥)
    (hri : (0 : Fin m → ℝ) ∈ euclideanRelativeInterior_fin m
      (effectiveDomain Set.univ (marginalValue F))) :
    (subgradientInequalitySet (marginalValue F) 0).Nonempty := by
  have hconv : is_convex_function (marginalValue F) :=
    partial_infimum_is_convex_function hF
  have hri' : (0 : Fin m → ℝ) ∈ intrinsicInterior ℝ (effective_domain (marginalValue F)) := by
    simpa [euclideanRelativeInterior_fin_eq_intrinsicInterior,
      effectiveDomain_univ_eq_effective_domain] using hri
  rw [subgradientInequalitySet_eq_subdifferential_of_nonempty_domain
    ⟨0, mem_effective_domain.mpr (lt_top_iff_ne_top.mpr hfin.1)⟩]
  exact subdifferential_nonempty_at_relativeInterior_point _ _ hconv hri'

/-- At a finite zero-section infimum, the coordinate supporting slopes of the
marginal are the negatives of its coordinate supporting multipliers. -/
theorem marginalSlopePreimage_eq_negMultiplierImage
    (hfin : marginalValue F 0 ≠ ⊤ ∧ marginalValue F 0 ≠ ⊥) :
    (dotProductEquiv ℝ (Fin m)) ⁻¹' subgradientInequalitySet (marginalValue F) 0 =
      (fun uStar : Fin m → ℝ => -uStar) ''
        {uStar | ERealFunction.IsSupportingMultiplier (marginalValue F)
          (dotProductEquiv ℝ (Fin m) uStar)} := by
  ext v
  constructor
  · intro hv
    refine ⟨-v, ?_, neg_neg v⟩
    apply (ERealFunction.isSupportingMultiplier_iff_neg_mem_slopeSet hfin _).2
    have hmem : dotProductEquiv ℝ (Fin m) v ∈ subgradientInequalitySet (marginalValue F) 0 := hv
    simpa using hmem
  · rintro ⟨uStar, huStar, rfl⟩
    change dotProductEquiv ℝ (Fin m) (-uStar) ∈ subgradientInequalitySet (marginalValue F) 0
    simpa using (ERealFunction.isSupportingMultiplier_iff_neg_mem_slopeSet hfin _).1 huStar

/-- At a finite zero-section infimum, the supporting multipliers are the negatives of the
coordinate supporting slopes of the marginal. -/
theorem multiplierSet_eq_negSlopeImage
    (hfin : marginalValue F 0 ≠ ⊤ ∧ marginalValue F 0 ≠ ⊥) :
    {uStar : Fin m → ℝ | ERealFunction.IsSupportingMultiplier (marginalValue F)
        (dotProductEquiv ℝ (Fin m) uStar)} =
      (fun v : Fin m → ℝ => -v) ''
        ((dotProductEquiv ℝ (Fin m)) ⁻¹' subgradientInequalitySet (marginalValue F) 0) := by
  rw [marginalSlopePreimage_eq_negMultiplierImage hfin, Set.image_image]
  simp

/-- At a finite, relative-interior zero-section infimum, the marginal upper
directional derivative is the support of the multiplier set in the opposite direction. -/
theorem marginalDerivative_zero_eq_multiplierSupport (hF : is_convex_function (Function.uncurry F))
    (hfin : marginalValue F 0 ≠ ⊤ ∧ marginalValue F 0 ≠ ⊥)
    (hri : (0 : Fin m → ℝ) ∈ euclideanRelativeInterior_fin m
      (effectiveDomain Set.univ (marginalValue F))) (u : Fin m → ℝ) :
    upperDirectionalDerivativeAt (marginalValue F) 0 u =
      SupportFunction.coordinate
        {uStar | ERealFunction.IsSupportingMultiplier (marginalValue F)
          (dotProductEquiv ℝ (Fin m) uStar)} (-u) := by
  have hconv : is_convex_function (marginalValue F) :=
    partial_infimum_is_convex_function hF
  obtain ⟨g, hg⟩ := marginalSlopeSet_nonempty_at_zero hF hfin hri
  have hproper : ProperConvexFunctionOn Set.univ (marginalValue F) := by
    refine ⟨(convexFunctionOn_univ_iff_is_convex_function _).2 hconv,
      ⟨(0, (marginalValue F 0).toReal), mem_epigraph_univ_iff.mpr ?_⟩, ?_⟩
    · rw [EReal.coe_toReal hfin.1 hfin.2]
    · intro y _ hbot
      have h := (show SatisfiesSubgradientInequality (marginalValue F) 0 g from hg) y
      rw [← EReal.coe_toReal hfin.1 hfin.2, hbot, ← EReal.coe_add] at h
      exact (EReal.bot_lt_coe _).not_ge h
  rw [upperDirectionalDerivativeAt_eq_support_of_mem_ri _ hproper hri,
    marginalSlopePreimage_eq_negMultiplierImage hfin, SupportFunction.coordinate_neg_image]

/-- A jointly convex bifunction with a finite zero-section infimum and
zero in the relative or ordinary interior of the primal domain has a supporting
multiplier. The marginal upper directional derivative is the negative
extended-real infimum of the pairings with all such multipliers. -/
theorem exists_multiplier_and_marginalDerivative_eq_neg_sInf
    (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (hF : is_convex_function (Function.uncurry F))
    (hfin : marginalValue F 0 ≠ ⊤ ∧ marginalValue F 0 ≠ ⊥)
    (hconsistent : (0 : Fin m → ℝ) ∈ euclideanRelativeInterior_fin m (primalDom F) ∨
      (0 : Fin m → ℝ) ∈ interior (primalDom F)) :
    (∃ uStar, ERealFunction.IsSupportingMultiplier (marginalValue F)
      (dotProductEquiv ℝ (Fin m) uStar)) ∧
    ∀ u : Fin m → ℝ,
      upperDirectionalDerivativeAt (marginalValue F) 0 u =
        -sInf ((fun uStar => ((dotProduct uStar u : ℝ) : EReal)) ''
          {uStar | ERealFunction.IsSupportingMultiplier (marginalValue F)
            (dotProductEquiv ℝ (Fin m) uStar)}) := by
  have hri := zero_mem_ri_marginalDomain F hconsistent
  constructor
  · obtain ⟨g, hg⟩ := marginalSlopeSet_nonempty_at_zero hF hfin hri
    have hpre : (dotProductEquiv ℝ (Fin m)).symm g ∈
        (dotProductEquiv ℝ (Fin m)) ⁻¹' subgradientInequalitySet (marginalValue F) 0 := by
      simpa using hg
    rw [marginalSlopePreimage_eq_negMultiplierImage hfin] at hpre
    obtain ⟨uStar, huStar, _⟩ := hpre
    exact ⟨uStar, huStar⟩
  · intro u
    rw [marginalDerivative_zero_eq_multiplierSupport hF hfin hri,
      SupportFunction.sInf_dotProduct_eq_neg_coordinate, neg_neg]

end Bifunction
