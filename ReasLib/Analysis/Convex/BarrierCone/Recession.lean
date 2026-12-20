/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.BarrierCone.Inner
public import ReasLib.Analysis.Convex.RecessionCone.Translation
import ReasLib.Analysis.InnerProductSpace.Chebyshev
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
public import ReasLib.Analysis.Convex.BarrierCone
public import ReasLib.Analysis.Convex.RecessionCone.Basic
public import ReasLib.Analysis.Convex.PolarCone
import ReasLib.Algebra.Order.Archimedean
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Barrier cone polarity and recession directions

For a nonempty closed convex set in a real Hilbert space, the negative
polar of its barrier cone is its translation recession cone. A functional
bounded above on the set pairs nonpositively with every recession direction.
Conversely, the residual of the projection detects translations that leave
the set.

In real locally convex spaces, the module proves the corresponding equality
for the ray recession cone using the algebraic dual and negative evaluation.
-/

open scoped InnerProductSpace Pointwise

universe u

namespace Set

variable {𝓗 : Type u} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]

/-- For a nonempty closed convex set in a complete real inner product space, the negative
polar of its barrier cone equals its translation recession cone. Positive growth along
a recession ray contradicts finite support. Conversely, the residual of projection onto
the set gives a barrier direction that detects a translate leaving the set. -/
public theorem polarCone_innerBarrierCone_eq_translationRecessionCone {C : Set 𝓗}
    (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) :
    polarCone (innerBarrierCone C) = translationRecessionCone C := by
  ext x
  constructor
  · intro hx
    rw [mem_translationRecessionCone_iff]
    intro y hy
    rcases Set.mem_add.1 hy with ⟨w, hw, z, hz, rfl⟩
    have hw' : w = x := by
      simpa using hw
    subst w
    let hC := isChebyshev_of_nonempty_isClosed_convex hC_nonempty hC_closed hC_convex
    let p := projectionPoint C hC (x + z)
    have hproj : p ∈ C ∧ ∀ v ∈ C, ⟪v - p, x + z - p⟫_ℝ ≤ 0 :=
      (eq_projectionPoint_iff_mem_and_inner_sub_right_nonpos hC hC_convex).mp rfl
    have hres_sup : SupportFunction.support_function_primal (C - ({p} : Set 𝓗)) (x + z - p) ≤ 0 :=
      SupportFunction.support_function_primal_sub_singleton_le_zero_iff.mpr hproj.2
    have hres_polar : x + z - p ∈ polarCone (C - ({p} : Set 𝓗)) := by
      rw [mem_polarCone_iff]
      rwa [SupportFunction.support_function_primal_apply_eq_sSup] at hres_sup
    have hres_bar_sub : x + z - p ∈ innerBarrierCone (C - ({p} : Set 𝓗)) := by
      exact polarCone_subset_innerBarrierCone (C - ({p} : Set 𝓗)) hres_polar
    have hres_bar : x + z - p ∈ innerBarrierCone C := by
      rw [innerBarrierCone_sub_singleton_eq (C := C) p] at hres_bar_sub
      exact hres_bar_sub
    rw [mem_polarCone_iff_forall_inner_nonpos] at hx
    have hx_nonpos : ⟪x + z - p, x⟫_ℝ ≤ 0 := hx (x + z - p) hres_bar
    have hy_nonpos : ⟪x + z - p, z - p⟫_ℝ ≤ 0 := by
      rw [real_inner_comm]
      exact hproj.2 z hz
    have hnorm_sq_nonpos : ‖x + z - p‖ ^ 2 ≤ 0 := by
      -- Split the residual against `x + (z - p)` and use the two nonpositive terms.
      calc
        ‖x + z - p‖ ^ 2 = ⟪x + z - p, x + z - p⟫_ℝ := by
          rw [real_inner_self_eq_norm_sq]
        _ = ⟪x + z - p, x⟫_ℝ + ⟪x + z - p, z - p⟫_ℝ := by
          calc
            _ = ⟪x + z - p, x + (z - p)⟫_ℝ := by
              exact congrArg (fun v => ⟪x + z - p, v⟫_ℝ) (by abel)
            _ = _ := inner_add_right _ _ _
        _ ≤ 0 := by
          linarith
    have hnorm_sq_zero : ‖x + z - p‖ ^ 2 = 0 := by
      refine le_antisymm hnorm_sq_nonpos ?_
      positivity
    have hres_zero : x + z - p = 0 := by
      apply norm_eq_zero.mp
      nlinarith [hnorm_sq_zero]
    have hxy_eq : x + z = p := by
      exact sub_eq_zero.mp hres_zero
    exact hxy_eq.symm ▸ hproj.1
  · intro hx
    rw [mem_polarCone_iff_forall_inner_nonpos]
    rcases hC_nonempty with ⟨y₀, hy₀⟩
    have hrec_cone : IsPositiveCone (translationRecessionCone C) := recessionCone_isCone hC_convex
    intro u hu
    by_contra hxu
    have hpos : 0 < ⟪x, u⟫_ℝ := by
      rw [real_inner_comm]
      exact lt_of_not_ge hxu
    have hray : ∀ n : ℕ, y₀ + (n : ℝ) • x ∈ C := by
      intro n
      cases n with
      | zero =>
          simpa only [Nat.cast_zero, zero_smul, add_zero] using hy₀
      | succ n =>
          have hn : 0 < (Nat.succ n : ℝ) := by positivity
          have hnx : (Nat.succ n : ℝ) • x ∈ translationRecessionCone C :=
            hrec_cone.smul_subset hn (Set.smul_mem_smul_set hx)
          have htranslate : (Nat.succ n : ℝ) • x + y₀ ∈ C :=
            (mem_translationRecessionCone_iff.mp hnx) (Set.add_mem_add (Set.mem_singleton _) hy₀)
          simpa only [add_comm] using htranslate
    exact not_mem_innerBarrierCone_of_nat_ray hray hpos hu

end Set

/-- Recession directions lie in the polar (with respect to flipped evaluation) of the barrier cone. -/
public theorem Set.rayRecessionCone_subset_polar_barrierCone
    {E : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E} (hCne : C.Nonempty) :
    Set.rayRecessionCone ℝ C ⊆
      (PointedCone.dual (R := ℝ)
            ((-LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ))).flip (Set.barrierCone (E := E) C) :
          Set E) := by
  classical
  intro y hy
  refine
    (PointedCone.mem_dual_neg_flip_eval_iff (E := E) (S := Set.barrierCone (E := E) C)
          (x := y)).2 ?_
  intro φ hφ
  obtain ⟨β, hβ⟩ := (Set.mem_barrierCone_iff C φ).mp hφ
  rcases hCne with ⟨x0, hx0C⟩
  have hmul_le : ∀ n : ℕ, (n : ℝ) * (φ y) ≤ β - φ x0 := by
    intro n
    have hn : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
    have hxny : x0 + (n : ℝ) • y ∈ C := (Set.mem_rayRecessionCone_iff.mp hy) hx0C (n : ℝ) hn
    have hbound : φ (x0 + (n : ℝ) • y) ≤ β := hβ (x0 + (n : ℝ) • y) hxny
    have hcalc : φ (x0 + (n : ℝ) • y) = φ x0 + (n : ℝ) * (φ y) := by
      simp [map_add, smul_eq_mul]
    have : φ x0 + (n : ℝ) * (φ y) ≤ β := by simpa [hcalc] using hbound
    linarith
  exact nonpos_of_forall_nsmul_le (φ y) (β - φ x0) (by simpa only [nsmul_eq_mul] using hmul_le)

/-- Under flipped negative evaluation, the polar of the barrier cone of a closed convex set
consists of recession directions. -/
public theorem Set.polar_barrierCone_subset_rayRecessionCone
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] {C : Set E}
    (hCclosed : IsClosed C) (hCconv : Convex ℝ C) :
    (PointedCone.dual (R := ℝ)
      ((-LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ))).flip (Set.barrierCone C) : Set E) ⊆
        Set.rayRecessionCone ℝ C := by
  intro y hy
  have hy_le := (PointedCone.mem_dual_neg_flip_eval_iff (Set.barrierCone C) y).mp hy
  refine Set.mem_rayRecessionCone_iff.mpr ?_
  intro x hx t ht
  by_contra hxt
  obtain ⟨f, u, hf, huz⟩ := geometric_hahn_banach_closed_point hCconv hCclosed hxt
  have hf_mem : (f : Module.Dual ℝ E) ∈ Set.barrierCone C :=
    (Set.mem_barrierCone_iff C f).mpr ⟨u, fun a ha => (hf a ha).le⟩
  have hfy : f y ≤ 0 := hy_le f hf_mem
  rw [map_add, map_smul, smul_eq_mul] at huz
  exact (not_lt_of_ge (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht hfy)))
    ((hf x hx).trans huz)

/-- The polar of the barrier cone of a nonempty closed convex set equals its ray recession
cone, with respect to flipped negative evaluation. -/
public theorem Set.polar_barrierCone_eq_rayRecessionCone
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] {C : Set E}
    (hCne : C.Nonempty) (hCclosed : IsClosed C) (hCconv : Convex ℝ C) :
    (PointedCone.dual (R := ℝ)
      ((-LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ))).flip (Set.barrierCone C) : Set E) =
        Set.rayRecessionCone ℝ C :=
  subset_antisymm (Set.polar_barrierCone_subset_rayRecessionCone hCclosed hCconv)
    (Set.rayRecessionCone_subset_polar_barrierCone hCne)
