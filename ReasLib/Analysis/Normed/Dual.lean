/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

public import ReasLib.Analysis.Normed.LinearMap
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The dual norm of a linear functional on a finite-dimensional real normed space, encoded as
the operator norm of the associated continuous linear functional. -/
public noncomputable def dualNorm (y : Module.Dual ℝ E) : ℝ :=
  ‖y.toContinuousLinearMap‖

/-- The dual norm of a linear functional is the operator norm of its associated continuous
linear functional. -/
public theorem dualNorm_eq_toContinuousLinearMap_norm (y : Module.Dual ℝ E) :
    dualNorm y = ‖y.toContinuousLinearMap‖ :=
  by rw [dualNorm]

/-- The dual norm of the underlying algebraic functional of a continuous real-linear
functional on a finite-dimensional normed space equals its operator norm. -/
public lemma dualNorm_coeStrongDual_eq_norm (g : StrongDual ℝ E) :
    dualNorm ((g : Module.Dual ℝ E)) = ‖g‖ := by
  -- The finite-dimensional coercion `StrongDual → Module.Dual` forgets no norm information.
  rw [dualNorm_eq_toContinuousLinearMap_norm]
  rfl

/-- For a linear functional on a finite-dimensional real normed space, the absolute value of the
pairing `y x` is bounded by `dualNorm y * ‖x‖`. -/
public theorem abs_apply_le_dual_norm_mul_norm (y : Module.Dual ℝ E) (x : E) :
    |y x| ≤ dualNorm y * ‖x‖ := by
  simpa [dualNorm, Real.norm_eq_abs] using y.toContinuousLinearMap.le_opNorm x

/-- The dual norm of a linear functional on a finite-dimensional real normed space is the
greatest value of the functional on the closed unit ball. -/
public theorem dualNorm_isGreatest_on_closedBall (y : Module.Dual ℝ E) :
    IsGreatest (y '' Metric.closedBall (0 : E) 1) (dualNorm y) := by
  let f : E →L[ℝ] ℝ := y.toContinuousLinearMap
  have hcompact : IsCompact (Metric.closedBall (0 : E) 1) := isCompact_closedBall (0 : E) 1
  have hnonempty : (Metric.closedBall (0 : E) 1).Nonempty :=
    Metric.nonempty_closedBall.2 zero_le_one
  obtain ⟨x, hx_mem, hx_max⟩ := hcompact.exists_isMaxOn hnonempty f.continuous.continuousOn
  have hdual_nonneg : 0 ≤ dualNorm y := by
    change 0 ≤ ‖y.toContinuousLinearMap‖
    exact norm_nonneg _
  have hyx_nonneg : 0 ≤ y x := by
    simpa [f] using hx_max (by simp : (0 : E) ∈ Metric.closedBall (0 : E) 1)
  have hdual_le : dualNorm y ≤ y x := by
    change ‖y‖ ≤ y x
    refine (ContinuousLinearMap.opNorm_le_iff hyx_nonneg).2 fun z ↦ ?_
    by_cases hz : z = 0
    · simp [hz]
    · let u : E := ‖z‖⁻¹ • z
      have hu_mem : u ∈ Metric.closedBall (0 : E) 1 := by
        refine mem_closedBall_zero_iff.mpr ?_
        dsimp [u]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
      have hneg_u_mem : -u ∈ Metric.closedBall (0 : E) 1 := by
        refine mem_closedBall_zero_iff.mpr ?_
        simpa using (mem_closedBall_zero_iff.mp hu_mem)
      have hu_le : y u ≤ y x := by
        simpa using hx_max hu_mem
      have hneg_u_le : y (-u) ≤ y x := by
        simpa using hx_max hneg_u_mem
      have hu_abs_le : |y u| ≤ y x := by
        refine abs_le.2 ⟨?_, hu_le⟩
        have hneg : -(y u) ≤ y x := by
          simpa using hneg_u_le
        simpa using neg_le_neg hneg
      have hz_decomp : ‖z‖ • u = z := by
        dsimp [u]
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]
      calc
        ‖y z‖ = ‖y (‖z‖ • u)‖ := by rw [hz_decomp]
        _ = ‖‖z‖ • y u‖ := by rw [map_smul]
        _ = ‖z‖ * ‖y u‖ := by simp
        _ ≤ ‖z‖ * y x := by
          gcongr
          simpa [Real.norm_eq_abs] using hu_abs_le
        _ = y x * ‖z‖ := by ring
  have hyx_le : y x ≤ dualNorm y := by
    calc
      y x ≤ |y x| := le_abs_self _
      _ ≤ dualNorm y * ‖x‖ := abs_apply_le_dual_norm_mul_norm y x
      _ ≤ dualNorm y := by
        simpa [mul_one] using
          mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx_mem) hdual_nonneg
  refine ⟨⟨x, hx_mem, le_antisymm hyx_le hdual_le⟩, ?_⟩
  rintro _ ⟨z, hz_mem, rfl⟩
  calc
    y z ≤ |y z| := le_abs_self _
    _ ≤ dualNorm y * ‖z‖ := abs_apply_le_dual_norm_mul_norm y z
    _ ≤ dualNorm y := by
      simpa [mul_one] using
        mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz_mem) hdual_nonneg

/-- Every linear functional on a finite-dimensional real normed space attains its dual norm
at a vector in the closed unit ball. -/
public theorem exists_dualNorm_eq_apply (y : Module.Dual ℝ E) :
    ∃ x : E, ‖x‖ ≤ 1 ∧ dualNorm y = y x := by
  rcases (dualNorm_isGreatest_on_closedBall y).1 with ⟨x, hx_mem, hxy⟩
  exact ⟨x, mem_closedBall_zero_iff.mp hx_mem, hxy.symm⟩

/-- A linear functional with positive dual norm on a finite-dimensional real normed space
attains its dual norm at a unit vector. -/
public lemma exists_unitDualNormWitnessOfPos (y : Module.Dual ℝ E) (hy : 0 < dualNorm y) :
    ∃ u : E, ‖u‖ = 1 ∧ y u = dualNorm y := by
  obtain ⟨u, hu_ball, hu_dual⟩ := exists_dualNorm_eq_apply y
  have hu_lower : 1 ≤ ‖u‖ := by
    -- The maximizing point cannot have norm strictly smaller than `1`, or the dual norm bound
    -- would force `dualNorm y = 0`.
    have hbound : dualNorm y ≤ dualNorm y * ‖u‖ := by
      calc
        dualNorm y = y u := hu_dual
        _ ≤ |y u| := le_abs_self _
        _ ≤ dualNorm y * ‖u‖ := abs_apply_le_dual_norm_mul_norm y u
    nlinarith
  exact ⟨u, le_antisymm hu_ball hu_lower, hu_dual.symm⟩

/-- The dual norm of a linear functional on a nontrivial finite-dimensional real normed space
is the greatest value of the functional on the unit sphere. -/
public theorem dualNorm_isGreatest_on_unit_sphere [Nontrivial E] (y : Module.Dual ℝ E) :
    IsGreatest (y '' Metric.sphere (0 : E) 1) (dualNorm y) := by
  by_cases hy : dualNorm y = 0
  · obtain ⟨x, hx⟩ : (Metric.sphere (0 : E) 1).Nonempty :=
      NormedSpace.sphere_nonempty.mpr zero_le_one
    refine ⟨?_, ?_⟩
    · refine ⟨x, hx, ?_⟩
      have hle : |y x| ≤ 0 := by
        simpa [hy] using abs_apply_le_dual_norm_mul_norm y x
      have hzero : y x = 0 := abs_eq_zero.mp <| le_antisymm hle (abs_nonneg _)
      simp [hy, hzero]
    · rintro _ ⟨x, hx, rfl⟩
      have hle : |y x| ≤ 0 := by
        simpa [hy, mem_sphere_zero_iff_norm.mp hx] using abs_apply_le_dual_norm_mul_norm y x
      have hzero : y x = 0 := abs_eq_zero.mp <| le_antisymm hle (abs_nonneg _)
      simp [hy, hzero]
  · obtain ⟨x, hxball, hxy⟩ := exists_dualNorm_eq_apply y
    have hynonneg : 0 ≤ dualNorm y := by
      rw [dualNorm_eq_toContinuousLinearMap_norm]
      exact norm_nonneg _
    have hypos : 0 < dualNorm y := lt_of_le_of_ne hynonneg (Ne.symm hy)
    have hxge : 1 ≤ ‖x‖ := by
      have hle : dualNorm y ≤ dualNorm y * ‖x‖ := by
        calc
          dualNorm y = |y x| := by rw [← hxy, abs_of_nonneg hynonneg]
          _ ≤ dualNorm y * ‖x‖ := abs_apply_le_dual_norm_mul_norm y x
      have hle' : dualNorm y * 1 ≤ dualNorm y * ‖x‖ := by
        simpa using hle
      exact le_of_mul_le_mul_left hle' hypos
    have hxnorm : ‖x‖ = 1 := le_antisymm hxball hxge
    have hx : x ∈ Metric.sphere (0 : E) 1 := mem_sphere_zero_iff_norm.mpr hxnorm
    refine ⟨⟨x, hx, hxy.symm⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    calc
      y x ≤ |y x| := le_abs_self _
      _ ≤ dualNorm y * ‖x‖ := abs_apply_le_dual_norm_mul_norm y x
      _ = dualNorm y := by rw [mem_sphere_zero_iff_norm.mp hx, mul_one]

section

open scoped BigOperators

variable {ι : Type u} [Fintype ι]
variable {E : ι → Type v}
variable [∀ i, NormedAddCommGroup (E i)]
variable [∀ i, NormedSpace ℝ (E i)]

/-- The coordinatewise pairing functional of a finite family of linear functionals, defined by
summing the factor functionals against the coordinate projections. -/
public def piDualPairing
    (v : ∀ i, Module.Dual ℝ (E i)) : Module.Dual ℝ (∀ i, E i) :=
  ∑ i, (v i).comp (LinearMap.proj i)

/-- Evaluation of the coordinatewise pairing functional is the coordinatewise sum of the factor
functionals. -/
@[simp] public theorem piDualPairing_apply
    (v : ∀ i, Module.Dual ℝ (E i)) (u : ∀ i, E i) :
    piDualPairing v u = ∑ i, v i (u i) := by
  simp [piDualPairing]

end
