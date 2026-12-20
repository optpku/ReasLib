/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.Biadjoint
public import ReasLib.Analysis.Convex.Bifunction.Closure
public import ReasLib.Analysis.Convex.Bifunction.OptimalValues
public import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Instances.Matrix

/-!
# Duality of convex perturbation programs

The dual of the concave adjoint has the same perturbation-value family as the
original convex program whenever graph closure fixes the bifunction. In
particular, this recovers the original perturbation family for a closed proper
convex bifunction.

Translating the primal parameter and adding a linear tilt expresses the new
primal and dual value functions as negatives of shifted Fenchel and adjoint
pairings, respectively. When the primal and dual values agree at the origin,
the primal lower limit and dual upper limit over neighborhoods of the origin
both recover the common value. This applies to the translated and tilted
programs when their optimal values agree.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Sections 30 and 34.
-/

public section

open scoped Matrix
open Filter

namespace Bifunction

/-- Dualizing the concave adjoint recovers the original convex perturbation family
whenever graph closure fixes the bifunction. -/
theorem dualPerturbation_adjoint_eq_of_closure_eq_self {m n : ℕ}
    {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal} (hF : ConvexBifunction F)
    (hclosed : convexBifunctionClosure F = F) :
    dualPerturbationFunctionOfConcaveProgram (adjointOfConvexBifunctionAsConcave ⟨F, hF⟩) =
      convexProgramAssociatedWith F := by
  exact congrArg convexProgramAssociatedWith
    (convexBiadjoint_eq_self_of_closure_eq_self (hF := hF) hclosed)

/-- The dual of the dual perturbation family is the original family for a closed
proper convex bifunction. -/
theorem dualPerturbation_adjoint_eq_of_closed_proper {m n : ℕ}
    {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hclosed : ClosedConvexBifunction F) (hproper : ProperConvexBifunction F) :
    dualPerturbationFunctionOfConcaveProgram (adjointOfConvexBifunctionAsConcave ⟨F, hclosed.1⟩) =
      convexProgramAssociatedWith F :=
  dualPerturbation_adjoint_eq_of_closure_eq_self hclosed.1
    (convexClosure_eq_self_of_closed_proper (hClosed := hclosed) (hProper := hproper))

/-- Equality of the tilted primal and dual optima gives equality of the two perturbation
values at the origin after translation and tilting. -/
theorem primalValueAtZero_eq_dualValueAtZero_translateTilt {m n : ℕ}
    {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal} (u : Fin m → ℝ) (xStar : Fin n → ℝ)
    (hGClosed : ClosedConvexBifunction (translatedTiltedBifunction F u xStar))
    (hEqualValues : HasEqualOptimalValuesForTranslatedTiltedPrograms F u xStar) :
    convexProgramAssociatedWith (translatedTiltedBifunction F u xStar) 0 =
      concaveProgramAssociatedWith
        (adjointOfConvexBifunctionAsConcave ⟨translatedTiltedBifunction F u xStar, hGClosed.1⟩)
        0 := by
  have hAdj (vStar : Fin m → ℝ) :
      adjointOfConvexBifunction ⟨translatedTiltedBifunction F u xStar, hGClosed.1⟩ 0 vStar =
        adjointCoord (translatedTiltedBifunction F u xStar) 0 vStar := by
    simp [adjointOfConvexBifunction, adjointCoord, adjoint, sInf_range, sub_eq_add_neg]
  change sInf (Set.range (translatedTiltedBifunction F u xStar 0)) =
    sSup (Set.range
      (fun vStar ↦ adjointOfConvexBifunction
        ⟨translatedTiltedBifunction F u xStar, hGClosed.1⟩ 0 vStar))
  rw [funext hAdj, range_adjointCoord_translateTilt_zero]
  change sInf (Set.range (translateTilt F u ((dotProductBilin ℝ ℝ).flip xStar) 0)) = _
  rw [translateTilt_zero]
  exact hEqualValues

/-- Translating and tilting a primal program gives the negative Fenchel pairing at
each shifted primal parameter and the prescribed tilt. -/
theorem translateTilt_primalValue_eq_neg_shiftedPairing {m n : ℕ}
    {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal} (u : Fin m → ℝ) (xStar : Fin n → ℝ) :
    convexProgramAssociatedWith (translatedTiltedBifunction F u xStar) =
      fun v ↦ -ERealConvex.fenchelConjugate (F (u + v)) xStar := by
  funext v
  have hObjective :
      translatedTiltedBifunction F u xStar v =
        translatedTiltedBifunction F (u + v) xStar 0 := by
    funext y
    simp only [translatedTiltedBifunction, translateTilt, add_zero]
  change sInf (Set.range (translatedTiltedBifunction F u xStar v)) = _
  rw [hObjective]
  exact sInf_translateTilt_zero_eq_neg_pairing (u + v) xStar

/-- The dual perturbation family of a translated and tilted convex program is the
negative original adjoint pairing at the translation parameter and each shifted dual coordinate. -/
theorem translateTilt_dualValue_eq_neg_shiftedPairing {m n : ℕ}
    {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal} (u : Fin m → ℝ) (xStar : Fin n → ℝ)
    (hGConvex : ConvexBifunction (translatedTiltedBifunction F u xStar)) :
    concaveProgramAssociatedWith
        (adjointOfConvexBifunctionAsConcave ⟨translatedTiltedBifunction F u xStar, hGConvex⟩) =
      fun yStar ↦ -adjointPairingCoord F u (xStar + yStar) := by
  funext yStar
  have hAdj (vStar : Fin m → ℝ) :
      adjointOfConvexBifunction ⟨translatedTiltedBifunction F u xStar, hGConvex⟩ yStar vStar =
        adjointCoord (translatedTiltedBifunction F u xStar) yStar vStar := by
    simp [adjointOfConvexBifunction, adjointCoord, adjoint, sInf_range, sub_eq_add_neg]
  change sSup (Set.range (adjointOfConvexBifunction
    ⟨translatedTiltedBifunction F u xStar, hGConvex⟩ yStar)) = _
  rw [funext hAdj, sSup_adjointCoord_eq_neg_pairing_zero,
    adjointPairingCoord_translateTilt_primalZero]

private theorem tendsto_add_real_at_zero {X : Type*} [TopologicalSpace X] [Zero X]
    (a : EReal) {f : X → ℝ} (hf : Continuous f) (hzero : f 0 = 0) :
    Tendsto (fun x ↦ a + (f x : EReal)) (nhds 0) (nhds a) := by
  have hPair : Tendsto (fun x ↦ (a, (f x : EReal))) (nhds 0) (nhds (a, (0 : EReal))) := by
    have h := (continuous_coe_real_ereal.comp hf).continuousAt (x := 0)
    rw [ContinuousAt, Function.comp_apply, hzero, EReal.coe_zero] at h
    exact tendsto_const_nhds.prodMk_nhds h
  have hAdd := EReal.continuousAt_add (p := (a, 0))
    (Or.inr EReal.zero_ne_bot) (Or.inr EReal.zero_ne_top)
  simpa only [ContinuousAt, add_zero, Function.comp_def] using hAdd.tendsto.comp hPair

/-- When the primal and dual perturbation values agree at zero, the primal lower
limit and dual upper limit over the full neighborhoods recover that common value. -/
theorem marginal_liminf_limsup_at_zero_of_eq {m n : ℕ}
    (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConvexBifunction F})
    (hEqual : convexProgramAssociatedWith F.1 0 =
      concaveProgramAssociatedWith (adjointOfConvexBifunctionAsConcave F) 0) :
    liminf (convexProgramAssociatedWith F.1) (nhds (0 : Fin m → ℝ)) =
        concaveProgramAssociatedWith (adjointOfConvexBifunctionAsConcave F) 0 ∧
      limsup (concaveProgramAssociatedWith (adjointOfConvexBifunctionAsConcave F))
          (nhds (0 : Fin n → ℝ)) = convexProgramAssociatedWith F.1 0 := by
  let p := convexProgramAssociatedWith F.1
  let q := concaveProgramAssociatedWith (adjointOfConvexBifunctionAsConcave F)
  change p 0 = q 0 at hEqual
  change liminf p (nhds 0) = q 0 ∧ limsup q (nhds 0) = p 0
  constructor
  · apply le_antisymm
    · rw [← hEqual]
      rw [← (tendsto_pure_nhds p 0).liminf_eq]
      exact liminf_le_liminf_of_le (pure_le_nhds 0)
    · change sSup (Set.range (adjointOfConvexBifunction F 0)) ≤ liminf p (nhds 0)
      refine sSup_le ?_
      rintro _ ⟨vStar, rfl⟩
      have hBound (v : Fin m → ℝ) :
          adjointOfConvexBifunction F 0 vStar - (v ⬝ᵥ vStar : ℝ) ≤ p v := by
        refine le_sInf ?_
        rintro _ ⟨y, rfl⟩
        have hPoint :
            adjointOfConvexBifunction F 0 vStar ≤ F.1 v y + (v ⬝ᵥ vStar : ℝ) := by
          unfold adjointOfConvexBifunction
          exact sInf_le ⟨(v, y), by simp⟩
        exact (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _))
          (Or.inl (EReal.coe_ne_top _))).2 hPoint
      have hLim := tendsto_add_real_at_zero (adjointOfConvexBifunction F 0 vStar)
        (f := fun v ↦ -(v ⬝ᵥ vStar)) (continuous_id.dotProduct continuous_const).neg
        (by simp)
      rw [← hLim.liminf_eq]
      exact liminf_le_liminf (Eventually.of_forall fun v ↦ by
        simpa only [EReal.coe_neg, sub_eq_add_neg] using hBound v)
  · apply le_antisymm
    · change limsup q (nhds 0) ≤ sInf (Set.range (F.1 0))
      refine le_sInf ?_
      rintro _ ⟨y, rfl⟩
      have hBound (yStar : Fin n → ℝ) : q yStar ≤ F.1 0 y - (y ⬝ᵥ yStar : ℝ) := by
        refine sSup_le ?_
        rintro _ ⟨vStar, rfl⟩
        change adjointOfConvexBifunction F yStar vStar ≤ _
        unfold adjointOfConvexBifunction
        exact sInf_le ⟨(0, y), by simp⟩
      have hLim := tendsto_add_real_at_zero (F.1 0 y)
        (f := fun yStar ↦ -(y ⬝ᵥ yStar)) (continuous_const.dotProduct continuous_id).neg
        (by simp)
      rw [← hLim.limsup_eq]
      exact limsup_le_limsup (Eventually.of_forall fun yStar ↦ by
        simpa only [EReal.coe_neg, sub_eq_add_neg] using hBound yStar)
    · rw [hEqual]
      rw [← (tendsto_pure_nhds q 0).limsup_eq]
      exact limsup_le_limsup_of_le (pure_le_nhds 0)

/-- The lower and upper perturbation limits at the origin after translation and tilting,
under equality of the tilted optimal values. -/
theorem translateTilt_liminf_limsup_at_zero {m n : ℕ}
    {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal} (u : Fin m → ℝ) (xStar : Fin n → ℝ)
    (hGClosed : ClosedConvexBifunction (translatedTiltedBifunction F u xStar))
    (hEqualValues : HasEqualOptimalValuesForTranslatedTiltedPrograms F u xStar) :
    liminf (convexProgramAssociatedWith (translatedTiltedBifunction F u xStar))
        (nhds (0 : Fin m → ℝ)) =
      concaveProgramAssociatedWith
        (adjointOfConvexBifunctionAsConcave ⟨translatedTiltedBifunction F u xStar, hGClosed.1⟩)
        0 ∧
      limsup (concaveProgramAssociatedWith
          (adjointOfConvexBifunctionAsConcave ⟨translatedTiltedBifunction F u xStar, hGClosed.1⟩))
          (nhds (0 : Fin n → ℝ)) =
        convexProgramAssociatedWith (translatedTiltedBifunction F u xStar) 0 :=
  marginal_liminf_limsup_at_zero_of_eq ⟨translatedTiltedBifunction F u xStar, hGClosed.1⟩
    (primalValueAtZero_eq_dualValueAtZero_translateTilt u xStar hGClosed hEqualValues)

end Bifunction
