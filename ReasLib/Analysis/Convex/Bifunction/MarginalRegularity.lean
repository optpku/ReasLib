/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.ConvexMultiplier
import ReasLib.Analysis.Convex.Bifunction.ProperSections
import ReasLib.Analysis.Convex.ImproperFunction
import ReasLib.Analysis.Convex.PartialInfimum
import ReasLib.Analysis.Convex.RelativeInterior.Continuous
import ReasLib.Analysis.Convex.Subdifferential.DirectionalClosure
import ReasLib.Analysis.Convex.SubdifferentialBounded

/-!
# Regularity of convex bifunction marginals

For a jointly convex bifunction with finite marginal value at zero, interiority
of zero in the primal domain makes the marginal proper. The marginal is finite
and continuous on the interior of the primal domain. The supporting multipliers
at zero, obtained by negating the marginal's supporting slopes, form a nonempty
closed bounded convex set.
-/

public section

open scoped Pointwise

namespace Bifunction

variable {m n : ℕ} (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal)

/-- A finite marginal at zero is proper if zero lies in the interior of the primal domain. -/
private theorem marginalProper_of_strictConsistency
    (hF : is_convex_function (Function.uncurry F))
    (hfin : marginalValue F 0 ≠ ⊤ ∧ marginalValue F 0 ≠ ⊥)
    (hstrict : (0 : Fin m → ℝ) ∈ interior (primalDom F)) :
    ProperConvexFunctionOn Set.univ (marginalValue F) := by
  obtain ⟨g, hg⟩ := marginalSlopeSet_nonempty_at_zero hF hfin
    (zero_mem_ri_marginalDomain F (Or.inr hstrict))
  exact ERealConvex.proper_of_mem_subdiff _
    ((convexFunctionOn_univ_iff_is_convex_function _).2
      (partial_infimum_is_convex_function hF)) 0 hfin g hg

/-- For a jointly convex bifunction, the interior of the primal domain is open and convex.
It is a neighborhood of zero when zero belongs to it. -/
private theorem interior_primalDom_open_convex_mem_zero
    (hF : is_convex_function (Function.uncurry F))
    (hstrict : (0 : Fin m → ℝ) ∈ interior (primalDom F)) :
    IsOpen (interior (primalDom F)) ∧ Convex ℝ (interior (primalDom F)) ∧
      (0 : Fin m → ℝ) ∈ interior (primalDom F) := by
  refine ⟨isOpen_interior, Convex.interior ?_, hstrict⟩
  have hdom : primalDom F = {u | (effective_domain (F u)).Nonempty} := by
    ext u
    change (∃ x, F u x ≠ ⊤) ↔ ∃ x, F u x < ⊤
    simp only [lt_top_iff_ne_top]
  rw [hdom]
  exact convex_parameterDomain (effective_domain_convex_of_is_convex_function hF)

/-- A proper marginal is finite throughout the interior of the primal domain. -/
private theorem marginalFiniteOn_interior
    (hproper : ProperConvexFunctionOn Set.univ (marginalValue F)) :
    ∀ u ∈ interior (primalDom F), marginalValue F u ≠ ⊤ ∧ marginalValue F u ≠ ⊥ := by
  intro u hu
  have hmem : u ∈ effectiveDomain Set.univ (marginalValue F) := by
    rw [marginalDomain_eq]
    exact interior_subset hu
  exact ⟨mem_effectiveDomain_imp_ne_top hmem, hproper.2.2 u (Set.mem_univ _)⟩

/-- A proper convex marginal is continuous on the interior of the primal domain. -/
private theorem marginalContinuousOn_interior
    (hproper : ProperConvexFunctionOn Set.univ (marginalValue F)) :
    ContinuousOn (marginalValue F) (interior (primalDom F)) := by
  let e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] (Fin m → ℝ) :=
    EuclideanSpace.equiv (ι := Fin m) (𝕜 := ℝ)
  have hpreim : (fun y : EuclideanSpace ℝ (Fin m) => y.ofLp) ⁻¹' primalDom F =
      e.symm '' primalDom F := by
    ext y
    constructor
    · intro hy
      exact ⟨e y, hy, e.symm_apply_apply y⟩
    · rintro ⟨u, hu, rfl⟩
      simpa [e] using hu
  have hcont := convexFunction_continuousOn_ri_effectiveDomain_of_proper hproper
  rw [marginalDomain_eq, hpreim] at hcont
  have hmaps : Set.MapsTo e.symm (interior (primalDom F))
      (euclideanRelativeInterior m (e.symm '' primalDom F)) := by
    intro u hu
    apply (mem_euclideanRelativeInterior_fin_iff (C := primalDom F) (x := u)).1
    rw [euclideanRelativeInterior_fin_eq_intrinsicInterior]
    exact interior_subset_intrinsicInterior hu
  simpa [e, Function.comp_def] using hcont.comp e.symm.continuous.continuousOn hmaps

/-- At an interior zero with finite marginal value, the coordinate supporting slopes
form a nonempty closed bounded convex set. -/
private theorem marginalSlopePreimage_geometry_at_zero
    (hF : is_convex_function (Function.uncurry F))
    (hfin : marginalValue F 0 ≠ ⊤ ∧ marginalValue F 0 ≠ ⊥)
    (hstrict : (0 : Fin m → ℝ) ∈ interior (primalDom F)) :
    let C := (dotProductEquiv ℝ (Fin m)) ⁻¹' subgradientInequalitySet (marginalValue F) 0
    C.Nonempty ∧ IsClosed C ∧ Bornology.IsBounded C ∧ Convex ℝ C := by
  let p := marginalValue F
  let C := (dotProductEquiv ℝ (Fin m)) ⁻¹' subgradientInequalitySet p 0
  have hp : is_convex_function p := partial_infimum_is_convex_function hF
  have hproper := marginalProper_of_strictConsistency F hF hfin hstrict
  obtain ⟨g, hg⟩ := marginalSlopeSet_nonempty_at_zero hF hfin
    (zero_mem_ri_marginalDomain F (Or.inr hstrict))
  have hspec := ERealConvex.directional_subdiff_spec p
    ((convexFunctionOn_univ_iff_is_convex_function p).2 hp) 0 hfin g
  refine ⟨⟨(dotProductEquiv ℝ (Fin m)).symm g, ?_⟩, hspec.2.1, ?_, hspec.2.2.1⟩
  · simpa [C, p] using hg
  have hint : (0 : Fin m → ℝ) ∈ interior (effective_domain p) := by
    rw [← effectiveDomain_univ_eq_effective_domain, marginalDomain_eq]
    exact hstrict
  have hbdd := subdifferential_bounded_at_interior_point p 0
    (fun y _ => hproper.2.2 y (Set.mem_univ _)) hp hint
  let e : (Fin m → ℝ) ≃L[ℝ] StrongDual ℝ (Fin m → ℝ) :=
    ((dotProductEquiv ℝ (Fin m)).trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv
  have hC : e '' C = strongDualSubdifferential p 0 := by
    rw [strongDualSubdifferential_eq_image_subdifferential]
    have hzero : (0 : Fin m → ℝ) ∈ effective_domain p :=
      mem_effective_domain.mpr (lt_top_iff_ne_top.mpr hfin.1)
    let d := dotProductEquiv ℝ (Fin m)
    let j : Module.Dual ℝ (Fin m → ℝ) ≃ₗ[ℝ] StrongDual ℝ (Fin m → ℝ) :=
      LinearMap.toContinuousLinearMap
    change (fun v => j (d v)) '' (d ⁻¹' subgradientInequalitySet p 0) = j '' subdifferential p 0
    rw [subgradientInequalitySet_eq_subdifferential hzero,
      ← Set.image_image j d, Set.image_preimage_eq _ d.surjective]
  rw [← hC] at hbdd
  simpa [Set.image_image, Function.comp_def] using e.symm.lipschitzWith.isBounded_image hbdd

/-- For a jointly convex bifunction with a finite marginal at zero and zero in the interior
of its primal domain, the supporting multipliers form a nonempty closed bounded convex set. -/
theorem multiplierSet_geometry_of_strictConsistency
    (hF : is_convex_function (Function.uncurry F))
    (hfin : marginalValue F 0 ≠ ⊤ ∧ marginalValue F 0 ≠ ⊥)
    (hstrict : (0 : Fin m → ℝ) ∈ interior (primalDom F)) :
    let K := {uStar : Fin m → ℝ | ERealFunction.IsSupportingMultiplier (marginalValue F)
      (dotProductEquiv ℝ (Fin m) uStar)}
    K.Nonempty ∧ IsClosed K ∧ Bornology.IsBounded K ∧ Convex ℝ K := by
  let C := (dotProductEquiv ℝ (Fin m)) ⁻¹' subgradientInequalitySet (marginalValue F) 0
  obtain ⟨hne, hclosed, hbdd, hconv⟩ := marginalSlopePreimage_geometry_at_zero F hF hfin hstrict
  dsimp only
  rw [multiplierSet_eq_negSlopeImage hfin]
  have hneg : (fun v : Fin m → ℝ => -v) '' C = -C := Set.image_neg_eq_neg
  change ((fun v : Fin m → ℝ => -v) '' C).Nonempty ∧
    IsClosed ((fun v : Fin m → ℝ => -v) '' C) ∧
    Bornology.IsBounded ((fun v : Fin m → ℝ => -v) '' C) ∧
    Convex ℝ ((fun v : Fin m → ℝ => -v) '' C)
  refine ⟨hne.image _, ?_, ?_, ?_⟩
  · let e : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ) := ContinuousLinearEquiv.neg ℝ
    exact (e.toHomeomorph.isClosed_image).2 hclosed
  · rw [hneg]
    exact hbdd.neg
  · rw [hneg]
    exact hconv.neg

/-- If a jointly convex bifunction has a finite zero-section infimum and zero lies in the
interior of the primal domain, its marginal is finite and continuous on an open convex
neighborhood of zero, and its supporting multipliers form a nonempty closed bounded convex set. -/
theorem marginalRegularity_of_strictConsistency
    (hF : is_convex_function (Function.uncurry F))
    (hfin : marginalValue F 0 ≠ ⊤ ∧ marginalValue F 0 ≠ ⊥)
    (hstrict : (0 : Fin m → ℝ) ∈ interior (primalDom F)) :
    let K := {uStar : Fin m → ℝ | ERealFunction.IsSupportingMultiplier (marginalValue F)
      (dotProductEquiv ℝ (Fin m) uStar)}
    ∃ U : Set (Fin m → ℝ), IsOpen U ∧ Convex ℝ U ∧ 0 ∈ U ∧
      (∀ u ∈ U, marginalValue F u ≠ ⊤ ∧ marginalValue F u ≠ ⊥) ∧
      ContinuousOn (marginalValue F) U ∧
      K.Nonempty ∧ IsClosed K ∧ Bornology.IsBounded K ∧ Convex ℝ K := by
  have hproper := marginalProper_of_strictConsistency F hF hfin hstrict
  obtain ⟨hopen, hconv, hzero⟩ := interior_primalDom_open_convex_mem_zero F hF hstrict
  exact ⟨interior (primalDom F), hopen, hconv, hzero, marginalFiniteOn_interior F hproper,
    marginalContinuousOn_interior F hproper,
    multiplierSet_geometry_of_strictConsistency F hF hfin hstrict⟩

/-- A bottom value makes a jointly convex bifunction’s marginal improper. -/
private theorem marginalImproper_of_exists_bot
    (hF : is_convex_function (Function.uncurry F))
    (hbot : ∃ u, marginalValue F u = ⊥) :
    ImproperConvexFunctionOn Set.univ (marginalValue F) := by
  refine ⟨(convexFunctionOn_univ_iff_is_convex_function _).2
    (partial_infimum_is_convex_function hF), ?_⟩
  rintro hproper
  obtain ⟨u, hu⟩ := hbot
  exact hproper.2.2 u (Set.mem_univ _) hu

/-- An improper convex marginal equals bottom on the relative interior of the primal domain. -/
private theorem marginal_eq_bot_on_ri
    (himproper : ImproperConvexFunctionOn Set.univ (marginalValue F)) :
    ∀ u ∈ euclideanRelativeInterior_fin m (primalDom F), marginalValue F u = ⊥ := by
  let e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] (Fin m → ℝ) :=
    EuclideanSpace.equiv (ι := Fin m) (𝕜 := ℝ)
  have hpreim : (fun y : EuclideanSpace ℝ (Fin m) => y.ofLp) ⁻¹' primalDom F =
      e.symm '' primalDom F := by
    ext y
    constructor
    · intro hy
      exact ⟨e y, hy, e.symm_apply_apply y⟩
    · rintro ⟨u, hu, rfl⟩
      simpa [e] using hu
  have h := improperConvexFunctionOn_eq_bot_on_ri_effectiveDomain himproper
  rw [marginalDomain_eq, hpreim] at h
  intro u hu
  simpa [e] using h (e.symm u) ((mem_euclideanRelativeInterior_fin_iff (x := u)).1 hu)

/-- Outside the primal domain, the marginal equals top. -/
private theorem marginal_eq_top_off_domain :
    ∀ u ∉ primalDom F, marginalValue F u = ⊤ := by
  intro u hu
  rw [← marginalDomain_eq, effectiveDomain_eq] at hu
  simpa [lt_top_iff_ne_top] using hu

/-- If a jointly convex bifunction has a bottom marginal value, the marginal equals bottom
throughout the relative interior of the primal domain and top outside the primal domain. -/
theorem marginalValues_of_exists_bot
    (hF : is_convex_function (Function.uncurry F))
    (hbot : ∃ u, marginalValue F u = ⊥) :
    (∀ u ∈ euclideanRelativeInterior_fin m (primalDom F), marginalValue F u = ⊥) ∧
    (∀ u ∉ primalDom F, marginalValue F u = ⊤) :=
  ⟨marginal_eq_bot_on_ri F (marginalImproper_of_exists_bot F hF hbot),
    marginal_eq_top_off_domain F⟩

end Bifunction
