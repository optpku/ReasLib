/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.FiberCritical
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions

/-!
# Analytic cuts along fibers

On a preconnected subset of a compact set, a positive analytic barrier that vanishes
on the complementary part of the compact set can be multiplied by a positive
quadratic in a test function. If the test function has a nonzero derivative in a
vertical direction at one point, the resulting barrier can be chosen to have
a nonzero vertical derivative there.

When the vertical directions are realized by curves in the fibers, maximization
on the compact fibers shows that the zero set of the barrier's derivative along
the analytic vertical field has the same projection image as the original set.
Analytic uniqueness gives the cut empty interior.
-/

public section

open Set Filter
open scoped Topology

/-- A positive barrier can be tilted by a positive
polynomial in a varying coordinate to give a nonzero directional derivative. -/
lemma ReasLib.exists_barrier_with_nonzero_fderiv_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {b w : E → ℝ} {x v : E}
    (hb : DifferentiableAt ℝ b x) (hw : DifferentiableAt ℝ w x) (hPos : 0 < b x)
    (hDw : fderiv ℝ w x v ≠ 0) :
    ∃ barrier : E → ℝ, (barrier = b ∨ barrier = fun z ↦ b z * (1 + (w z - w x + 1)^2)) ∧
      fderiv ℝ barrier x v ≠ 0 := by
  -- Keep the old barrier unless its derivative on the chosen direction is zero.
  by_cases hDb : fderiv ℝ b x v = 0
  · refine ⟨_, Or.inr rfl, ?_⟩
    have hwDeriv := ((hw.hasFDerivAt.sub_const (w x)).add_const 1).pow 2
    have hProduct := hb.hasFDerivAt.fun_mul (hwDeriv.const_add 1)
    -- At the base point the multiplier contributes exactly `2 * Dw(v)`.
    rw [hProduct.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul,
      hDb, mul_zero, add_zero, sub_self, zero_add, Nat.reduceSub, pow_one, nsmul_eq_mul, mul_one]
    have hTwo : (↑(2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero 1)
    exact mul_ne_zero hPos.ne' (mul_ne_zero hTwo hDw)
  · exact ⟨b, Or.inl rfl, hDb⟩

/-- A cut by an analytic vertical derivative preserves
the projection image and has empty interior. The vertical field may be an
unnormalized cofactor column; only its kernel property and one nonzero test matter. -/
lemma ReasLib.exists_analytic_barrier_cut {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K S : Set E} {project : E → F} {b w : E → ℝ} {vertical : E → E} {x : E}
    (hK : IsCompact K) (hSK : S ⊆ K) (hConnected : IsPreconnected S)
    (hProject : ContinuousOn project K) (hbCont : ContinuousOn b K) (hwCont : ContinuousOn w K)
    (hb : AnalyticOnNhd ℝ b S) (hw : AnalyticOnNhd ℝ w S)
    (hPos : ∀ z ∈ S, 0 < b z) (hZero : ∀ z ∈ K \ S, b z = 0)
    (hLift : ∀ z ∈ S, ∀ v, fderiv ℝ project z v = 0 →
      ∃ γ : ℝ → E, γ 0 = z ∧ HasDerivAt γ v 0 ∧
        ∀ᶠ t in 𝓝 0, γ t ∈ S ∧ project (γ t) = project z)
    (hField : AnalyticOnNhd ℝ vertical S)
    (hVertical : ∀ z ∈ S, fderiv ℝ project z (vertical z) = 0)
    (hx : x ∈ S) (hDx : fderiv ℝ w x (vertical x) ≠ 0) :
    ∃ barrier : E → ℝ, (barrier = b ∨ barrier = fun z ↦ b z * (1 + (w z - w x + 1)^2)) ∧
      let cut := fun z ↦ fderiv ℝ barrier z (vertical z)
      AnalyticOnNhd ℝ cut S ∧ project '' S = project '' {z ∈ S | cut z = 0} ∧
        interior {z ∈ S | cut z = 0} = ∅ := by
  -- Tilt the barrier once and retain the hypotheses needed for fiber maximization.
  obtain ⟨barrier, hChoice, hDxBarrier⟩ := ReasLib.exists_barrier_with_nonzero_fderiv_apply
    (hb x hx).differentiableAt (hw x hx).differentiableAt (hPos x hx) hDx
  let cut := fun z ↦ fderiv ℝ barrier z (vertical z)
  have hMultiplierCont : ContinuousOn (fun z ↦ 1 + (w z - w x + 1)^2) K :=
    continuousOn_const.add (((hwCont.sub continuousOn_const).add continuousOn_const).pow 2)
  have hBarrierCont : ContinuousOn barrier K := hChoice.elim
    (fun h ↦ h.symm ▸ hbCont) (fun h ↦ h.symm ▸ hbCont.mul hMultiplierCont)
  have hBarrier : AnalyticOnNhd ℝ barrier S := by
    rcases hChoice with h | h
    · exact h.symm ▸ hb
    · rw [h]
      intro z hz
      exact (hb z hz).mul (analyticAt_const.add
        ((((hw z hz).sub analyticAt_const).add analyticAt_const).pow 2))
  have hBarrierPos (z) (hz : z ∈ S) : 0 < barrier z := by
    rcases hChoice with h | h
    · exact h.symm ▸ hPos z hz
    · rw [h]
      exact mul_pos (hPos z hz) (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))
  have hBarrierZero (z) (hz : z ∈ K \ S) : barrier z = 0 := by
    rcases hChoice with h | h
    · exact h.symm ▸ hZero z hz
    · simp only [h, hZero z hz, zero_mul]
  -- Evaluation of the analytic derivative on the analytic vertical field is analytic.
  have hCut : AnalyticOnNhd ℝ cut S := by
    intro z hz
    exact ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).analyticAt_bilinear _).comp
      ((hBarrier.fderiv z hz).prod (hField z hz))
  refine ⟨barrier, hChoice, hCut, ?_, ?_⟩
  · refine Subset.antisymm ?_ (image_mono fun _ hz ↦ hz.1)
    -- A fiber maximizer is critical on every vertical vector, hence on the chosen field.
    rw [ReasLib.image_eq_image_fiber_critical_of_curves hK hSK hProject hBarrierCont hBarrierPos
      hBarrierZero (fun z hz ↦ (hBarrier z hz).differentiableAt) hLift]
    exact image_mono fun z hz ↦ ⟨hz.1, hz.2 _ (hVertical z hz.1)⟩
  · -- If the cut contained an open set, analytic uniqueness would force it to vanish at `x`.
    refine Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ hDxBarrier ?_
    have hNear : ∀ᶠ y in 𝓝 z, y ∈ S ∧ cut y = 0 := mem_interior_iff_mem_nhds.mp hz
    have hzS : z ∈ S := (interior_subset hz).1
    exact hCut.eqOn_zero_of_preconnected_of_eventuallyEq_zero hConnected hzS
      (hNear.mono fun _ hy ↦ hy.2) hx
