/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Transport of Lp functions along linear maps

Composition on values preserves commutative squares, injectivity, one-sided
inverses and linear isometries for every exponent from 1 to infinity.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

variable {Ω 𝕜 X Y Z Q : Type*} [MeasurableSpace Ω] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [NormedAddCommGroup Q] [NormedSpace 𝕜 Q]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure Ω}

namespace ContinuousLinearMap

theorem sub_compLpL (A B : X →L[𝕜] Y) :
    (A - B).compLpL p μ = A.compLpL p μ - B.compLpL p μ := by
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  filter_upwards [(A - B).coeFn_compLpL f, A.coeFn_compLpL f, B.coeFn_compLpL f,
    Lp.coeFn_sub (A.compLpL p μ f) (B.compLpL p μ f)] with x h h₁ h₂ hs
  rw [sub_apply, h, hs, Pi.sub_apply, h₁, h₂, sub_apply]

@[simp] theorem one_compLpL :
    (1 : X →L[𝕜] X).compLpL p μ = 1 := by
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  exact (1 : X →L[𝕜] X).coeFn_compLpL f

theorem compLpL_comp_apply (A : Y →L[𝕜] Z) (B : X →L[𝕜] Y) (f : Lp X p μ) :
    (A.comp B).compLpL p μ f = A.compLpL p μ (B.compLpL p μ f) := by
  apply Lp.ext
  filter_upwards [(A.comp B).coeFn_compLpL f,
    A.coeFn_compLpL (B.compLpL p μ f), B.coeFn_compLpL f] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, comp_apply]

theorem compLpL_comp (A : Y →L[𝕜] Z) (B : X →L[𝕜] Y) :
    (A.comp B).compLpL p μ = (A.compLpL p μ).comp (B.compLpL p μ) :=
  ext <| A.compLpL_comp_apply B

theorem compLpL_commutation (A : X →L[𝕜] Y) (B : Y →L[𝕜] Z)
    (C : X →L[𝕜] Q) (D : Q →L[𝕜] Z) (h : ∀ x, B (A x) = D (C x)) (f : Lp X p μ) :
    B.compLpL p μ (A.compLpL p μ f) = D.compLpL p μ (C.compLpL p μ f) := by
  rw [← compLpL_comp_apply, ← compLpL_comp_apply, show B.comp A = D.comp C from ext h]

theorem compLpL_injective (A : X →L[𝕜] Y) (h : Function.Injective A) :
    Function.Injective (A.compLpL p μ) := by
  intro f g hfg
  apply Lp.ext
  filter_upwards [A.coeFn_compLpL f, A.coeFn_compLpL g] with x hf hg
  apply h
  rw [← hf, ← hg, hfg]

theorem compLpL_leftInverse (A : X →L[𝕜] Y) (B : Y →L[𝕜] X) (h : Function.LeftInverse B A) :
    Function.LeftInverse (B.compLpL p μ) (A.compLpL p μ) := by
  intro f
  apply Lp.ext
  filter_upwards [B.coeFn_compLpL (A.compLpL p μ f), A.coeFn_compLpL f] with x hB hA
  rw [hB, hA, h]

end ContinuousLinearMap

variable (p μ)

def LinearIsometry.compLp (A : X →ₗᵢ[𝕜] Y) : Lp X p μ →ₗᵢ[𝕜] Lp Y p μ where
  toLinearMap := (A.toContinuousLinearMap.compLpL p μ).toLinearMap
  norm_map' f := by
    have h : ∀ᵐ x ∂μ, ‖A.toContinuousLinearMap.compLpL p μ f x‖ = ‖f x‖ := by
      filter_upwards [A.toContinuousLinearMap.coeFn_compLpL f] with x hx
      rw [hx, LinearIsometry.coe_toContinuousLinearMap, A.norm_map]
    exact le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun _ e => e.le))
      (Lp.norm_le_norm_of_ae_le (h.mono fun _ e => e.ge))

def LinearIsometryEquiv.compLp (A : X ≃ₗᵢ[𝕜] Y) : Lp X p μ ≃ₗᵢ[𝕜] Lp Y p μ where
  toFun := A.toLinearIsometry.compLp p μ
  invFun := A.symm.toLinearIsometry.compLp p μ
  left_inv := ContinuousLinearMap.compLpL_leftInverse
    A.toLinearIsometry.toContinuousLinearMap A.symm.toLinearIsometry.toContinuousLinearMap
    A.symm_apply_apply
  right_inv := ContinuousLinearMap.compLpL_leftInverse
    A.symm.toLinearIsometry.toContinuousLinearMap A.toLinearIsometry.toContinuousLinearMap
    A.apply_symm_apply
  map_add' := (A.toLinearIsometry.compLp p μ).map_add
  map_smul' := (A.toLinearIsometry.compLp p μ).map_smul
  norm_map' := (A.toLinearIsometry.compLp p μ).norm_map

variable {p μ}

theorem LinearIsometryEquiv.coeFn_compLp (A : X ≃ₗᵢ[𝕜] Y) (f : Lp X p μ) :
    A.compLp p μ f =ᵐ[μ] fun x => A (f x) :=
  A.toLinearIsometry.toContinuousLinearMap.coeFn_compLpL f
