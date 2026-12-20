/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Process.Adjoint
public import ReasLib.Analysis.Convex.Process.Indicator
public import ReasLib.Analysis.Convex.Bifunction.ConvolutionAdjoint
public import ReasLib.Analysis.Convex.Bifunction.IndicatorPairing
import ReasLib.Analysis.Convex.Conjugate.Indicator
import ReasLib.Analysis.Convex.InfimalConvolution.Indicator

/-!
# Adjoints of convex process indicators

The infimal convolution of two indicator bifunctions equals the indicator of the
fiberwise Minkowski sum of their convex processes. When the relative interiors of
the process domains intersect, the coordinate adjoint of this indicator is the
supremum convolution of the two indicator adjoints in the second variable, using
concave extended-real addition.

For a single process, the coordinate adjoint of its indicator is the negative
indicator of the supremum-oriented adjoint fiber. The algebraic-dual formula
evaluates the bifunction adjoint at the negatives of the two dual vectors.
-/

@[expose] public section

open scoped Pointwise

namespace ConvexProcess

/-- The infimal convolution of the indicator bifunctions of two convex processes equals
the indicator bifunction of their fiberwise Minkowski sum. -/
lemma infimalConvolution_indicator_eq_indicator_add {m n : ℕ}
    (A₁ A₂ : ConvexProcess m n) :
    bifunctionInfimalConvolution
        (indicatorFiberwiseProperConvex A₁)
        (indicatorFiberwiseProperConvex A₂) =
      ConvexProcess.indicatorBifunction (ConvexProcess.add A₁ A₂) := by
  funext u
  rw [Bifunction.infimalConvolution_slice]
  change infimal_convolution (extendedIndicator (A₁.toSetValued u))
    (extendedIndicator (A₂.toSetValued u)) = extendedIndicator ((A₁.add A₂).toSetValued u)
  rw [add_toSetValued]
  change infimal_convolution (extendedIndicator (A₁.toSetValued u))
    (extendedIndicator (A₂.toSetValued u)) = extendedIndicator (A₁.toSetValued u + A₂.toSetValued u)
  let C : Fin 2 → Set (Fin n → ℝ) := fun i =>
    if i = 0 then A₁.toSetValued u else A₂.toSetValued u
  have hIndicator (i : Fin 2) :
      (if i = 0 then extendedIndicator (A₁.toSetValued u)
        else extendedIndicator (A₂.toSetValued u)) = extendedIndicator (C i) := by
    split <;> simp_all [C]
  calc
    _ = infimalConvolutionFamily (fun i : Fin 2 =>
        if i = 0 then extendedIndicator (A₁.toSetValued u)
        else extendedIndicator (A₂.toSetValued u)) :=
      infimal_convolution_eq_family_two _ _
    _ = extendedIndicator (A₁.toSetValued u + A₂.toSetValued u) := by
      simp_rw [hIndicator]
      rw [infimalConvolutionFamily_extendedIndicator]
      simp [C, Fin.sum_univ_two]

/-- The relative-interior qualification on the process domains is the same for their indicators. -/
private theorem indicatorDomains_ri_nonempty {m n : ℕ}
    (A₁ A₂ : ConvexProcess m n)
    (hri : Set.Nonempty (intrinsicInterior ℝ A₁.dom ∩ intrinsicInterior ℝ A₂.dom)) :
    (intrinsicInterior ℝ (bifunctionDom (ConvexProcess.indicatorBifunction A₁)) ∩
        intrinsicInterior ℝ (bifunctionDom (ConvexProcess.indicatorBifunction A₂))).Nonempty := by
  -- Step 1: the indicator bifunction has the same parameter domain as the original convex
  -- process, so the two relative-interior formulations are identical.
  simpa only [bifunctionDom_indicator_eq_dom] using hri

/-- If the relative interiors of the process domains intersect, the coordinate adjoint
of the indicator of the sum is the second-variable supremum convolution of the two
indicator adjoints, with concave extended-real addition. -/
theorem adjointCoord_indicator_add {m n : ℕ}
    (A₁ A₂ : ConvexProcess m n)
    (hri : (intrinsicInterior ℝ A₁.dom ∩ intrinsicInterior ℝ A₂.dom).Nonempty) :
    Bifunction.adjointCoord (ConvexProcess.indicatorBifunction (ConvexProcess.add A₁ A₂)) =
      Bifunction.supConvolutionInSecond
        (Bifunction.adjointCoord (ConvexProcess.indicatorBifunction A₁))
        (Bifunction.adjointCoord (ConvexProcess.indicatorBifunction A₂)) := by
  rw [← infimalConvolution_indicator_eq_indicator_add A₁ A₂]
  exact Bifunction.adjointCoord_infimalConvolution
    A₁.indicatorFiberwiseProperConvex A₂.indicatorFiberwiseProperConvex
    A₁.indicatorBifunction_convex A₂.indicatorBifunction_convex
    (indicatorDomains_ri_nonempty A₁ A₂ hri)

/-- At the negatives of the two dual vectors, the bifunction adjoint of a process indicator
is the negative indicator of the supremum-oriented algebraic adjoint fiber. -/
theorem bifunctionAdjoint_indicator_eq_negIndicator {m n : ℕ} (A : ConvexProcess m n)
    (q : Module.Dual ℝ (Fin n → ℝ)) (p : Module.Dual ℝ (Fin m → ℝ)) :
    bifunctionAdjoint A.indicatorBifunction (-q) (-p) =
      negIndicatorEReal (A.adjoint.toSetValued q) p := by
  classical
  let U := Fin m → ℝ
  let X := Fin n → ℝ
  let φ : Module.Dual ℝ (U × X) :=
    (-p).comp (LinearMap.fst ℝ U X) - (-q).comp (LinearMap.snd ℝ U X)
  let K : PointedCone ℝ (U × X) := A.graphCone.toPointedCone A.zero_mem
  let pairing := Module.Dual.eval ℝ (U × X)
  have hGraph (z : U × X) :
      A.indicatorBifunction z.1 z.2 = extendedIndicator (K : Set (U × X)) z := by
    change _ = extendedIndicator (A.graphCone : Set (U × X)) z
    rw [A.coe_graphCone]
    exact SetValuedOperator.indicatorBifunction_apply_eq_graphIndicator A.toSetValued z
  have hAdjoint :
      bifunctionAdjoint A.indicatorBifunction (-q) (-p) =
        -fenchelConjugateBilin pairing (extendedIndicator (K : Set (U × X))) φ := by
    rw [bifunctionAdjoint, iInf_prod', fenchelConjugateBilin_apply, sSup_range]
    let term (z : U × X) := (pairing z φ : EReal) - extendedIndicator (K : Set _) z
    have hNeg : -(⨆ z, term z) = ⨅ z, -term z :=
      congrArg OrderDual.ofDual (EReal.negOrderIso.map_iSup term)
    change _ = -(⨆ z, term z)
    rw [hNeg]
    refine iInf_congr fun z => ?_
    change (((-q) z.2 : ℝ) : EReal) + -(((-p) z.1 : ℝ) : EReal) + A.indicatorBifunction z.1 z.2 =
      -((φ z : EReal) - extendedIndicator (K : Set (U × X)) z)
    rw [hGraph z, EReal.neg_sub (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))]
    have hPairing : (-q) z.2 - (-p) z.1 = -φ z := by
      change (-q) z.2 - (-p) z.1 = -((-p) z.1 - (-q) z.2)
      ring
    rw [← sub_eq_add_neg, ← EReal.coe_sub, hPairing, EReal.coe_neg]
  have hMem :
      φ ∈ PointedCone.dual (-pairing) (K : Set (U × X)) ↔
        p ∈ A.adjoint.toSetValued q := by
    rw [mem_adjoint_iff, PointedCone.mem_dual]
    change (∀ z ∈ K, 0 ≤ (-pairing) z φ) ↔ _
    have hEval (u : U) (x : X) :
        (-pairing) (u, x) φ =
          p u - q x := by
      change -((-p) u - (-q) x) = _
      simp only [LinearMap.neg_apply]
      ring
    constructor
    · intro h u x hx
      exact sub_nonneg.mp (hEval u x ▸ h (u, x) hx)
    · rintro h ⟨u, x⟩ hx
      rw [hEval]
      exact sub_nonneg.mpr (h u x hx)
  change bifunctionAdjoint A.indicatorBifunction (-q) (-p) = _
  rw [hAdjoint, fenchelConjugateBilin_indicator_pointedCone, negIndicatorEReal_apply]
  by_cases hu : p ∈ A.adjoint.toSetValued q
  · rw [extendedIndicator_of_mem (hMem.mpr hu), extendedIndicator_of_mem hu]
  · rw [extendedIndicator_of_not_mem (fun h => hu (hMem.mp h)), extendedIndicator_of_not_mem hu]

/-- The coordinate adjoint of a process indicator is the negative indicator of
the supremum-oriented adjoint fiber. -/
theorem adjointCoord_indicator_eq_negIndicator {m n : ℕ} (A : ConvexProcess m n)
    (q : Fin n → ℝ) (p : Fin m → ℝ) :
    Bifunction.adjointCoord A.indicatorBifunction q p =
      negIndicatorEReal ((adjointCoordOriented .supremum A).toSetValued q) p := by
  have hSigned := bifunctionAdjoint_indicator_eq_negIndicator A
    (dotProductEquiv ℝ (Fin n) q) (dotProductEquiv ℝ (Fin m) p)
  have hTransport : Bifunction.adjointCoord A.indicatorBifunction q p =
      negIndicatorEReal (A.adjoint.toSetValued (dotProductEquiv ℝ (Fin n) q))
        (dotProductEquiv ℝ (Fin m) p) := by
    rw [← hSigned]
    unfold Bifunction.adjointCoord Bifunction.adjoint bifunctionAdjoint
    rw [iInf_prod']
    apply iInf_congr
    rintro ⟨u, x⟩
    change A.indicatorBifunction u x - (↑(dotProduct x q) : EReal) + (↑(dotProduct u p) : EReal) =
      (((-dotProductEquiv ℝ (Fin n) q) x : ℝ) : EReal) +
        -(((-dotProductEquiv ℝ (Fin m) p) u : ℝ) : EReal) + A.indicatorBifunction u x
    simp [LinearMap.neg_apply, dotProductEquiv_apply_apply, sub_eq_add_neg,
      add_comm, add_left_comm, dotProduct_comm]
  rw [hTransport]
  have hMem := mem_adjoint_dotProduct_iff A q p
  by_cases h : p ∈ (adjointCoordOriented .supremum A).toSetValued q
  · rw [negIndicatorEReal_of_mem (hMem.mpr h), negIndicatorEReal_of_mem h]
  · rw [negIndicatorEReal_of_not_mem (fun hp ↦ h (hMem.mp hp)), negIndicatorEReal_of_not_mem h]

end ConvexProcess
