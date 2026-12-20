/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
Upstream project: https://github.com/scottnarmstrong/DeGiorgi
-/

-- Modified 2026-04-28: updated internal import paths for project namespace
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.PositivePart
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.BallExtension.SmoothApproximation
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.WeakFormulation.WeightedEstimates

/-!
# De Giorgi Iteration: Cutoff Admissibility

This module packages the truncation and cutoff-admissibility layer used at the
start of the De Giorgi iteration.
-/

noncomputable section

open MeasureTheory Metric Filter
open scoped NNReal
open scoped ENNReal

namespace DeGiorgi

/-- Positive-part truncation `(u-k)₊`. -/
def positivePartSub {α : Type*} (u : α → ℝ) (k : ℝ) : α → ℝ :=
  fun x => max (u x - k) 0

lemma positivePartSub_nonneg {α : Type*} {u : α → ℝ} {k : ℝ} {x : α} :
    0 ≤ positivePartSub u k x := by
  simp [positivePartSub]

lemma positivePartSub_sq_ge_gap_sq_of_lt
    {α : Type*} {u : α → ℝ} {θ lam : ℝ} {x : α}
    (hθl : θ < lam) (hxl : lam < u x) :
    (lam - θ) ^ 2 ≤ |positivePartSub u θ x| ^ 2 := by
  have hgap_pos : 0 < lam - θ := sub_pos.mpr hθl
  have hpos : 0 < u x - θ := by linarith
  have hle : lam - θ ≤ u x - θ := by linarith
  have hpp : positivePartSub u θ x = u x - θ := by
    simp [positivePartSub, max_eq_left (le_of_lt hpos)]
  rw [hpp, abs_of_nonneg (le_of_lt hpos)]
  nlinarith

section CutoffAdmissibility

variable {d : ℕ} [NeZero d]

local notation "E" => AmbientSpace d

/-- Generalized De Giorgi cutoff test `η² (u-k)₊` for an arbitrary scalar
cutoff `η`. -/
def deGiorgiCutoffTestGeneral
    (η u : E → ℝ) (k : ℝ) : E → ℝ :=
  fun x => η x * (η x * positivePartSub u k x)

omit [NeZero d] in
lemma eq_zero_of_not_mem_tsupport
    {f : E → ℝ} {x : E} (hx : x ∉ tsupport f) : f x = 0 := by
  by_contra hfx
  exact hx (subset_tsupport f (Function.mem_support.mpr hfx))

omit [NeZero d] in
lemma hasCompactSupport_of_tsupport_subset_ball
    {f : E → ℝ} {x₀ : E} {s : ℝ}
    (hsub : tsupport f ⊆ Metric.ball x₀ s) :
    HasCompactSupport f := by
  apply HasCompactSupport.intro' (isCompact_closedBall x₀ s) isClosed_closedBall
  intro x hx
  apply eq_zero_of_not_mem_tsupport
  intro hxt
  exact hx <| Metric.ball_subset_closedBall (hsub hxt)

omit [NeZero d] in
lemma deGiorgiCutoffTestGeneral_hasCompactSupport
    {η u : E → ℝ} {k : ℝ}
    (hη_comp : HasCompactSupport η) :
    HasCompactSupport (deGiorgiCutoffTestGeneral η u k) := by
  let h : HasCompactSupport (deGiorgiCutoffTestGeneral η u k) :=
    hη_comp.smul_right (f' := fun x => η x * positivePartSub u k x)
  exact h

omit [NeZero d] in
lemma deGiorgiCutoffTestGeneral_tsupport_subset
    {Ω : Set E} {η u : E → ℝ} {k : ℝ}
    (hη_sub : tsupport η ⊆ Ω) :
    tsupport (deGiorgiCutoffTestGeneral η u k) ⊆ Ω := by
  let h : tsupport (deGiorgiCutoffTestGeneral η u k) ⊆ Ω :=
    (tsupport_smul_subset_left η (fun x => η x * positivePartSub u k x)).trans hη_sub
  exact h

/-- Truncate at any level on an open set of finite measure. -/
noncomputable def MemW1pWitness.posPartSub
    {Ω : Set E} [IsFiniteMeasure (volume.restrict Ω)]
    (hΩ : IsOpen Ω) {p : ℝ≥0∞} (hp : 1 ≤ p) {u : E → ℝ}
    (hw : MemW1pWitness p u Ω) (k : ℝ) :
    MemW1pWitness p (positivePartSub u k) Ω :=
  (hw.subConst_of_one_le hp hΩ k).positivePart hΩ hp

@[simp] theorem MemW1pWitness.posPartSub_weakGrad
    {Ω : Set E} [IsFiniteMeasure (volume.restrict Ω)]
    (hΩ : IsOpen Ω) {p : ℝ≥0∞} (hp : 1 ≤ p) {u : E → ℝ}
    (hw : MemW1pWitness p u Ω) (k : ℝ) :
    (hw.posPartSub hΩ hp k).weakGrad = fun x => if k < u x then hw.weakGrad x else 0 := by
  simp only [posPartSub, positivePart_weakGrad, sub_pos]
  rfl

/-- Truncation on a ball, including empty balls. -/
noncomputable def MemW1pWitness.posPartSubOnBall
    {u : E → ℝ} {x₀ : E} {s : ℝ} (hw : MemW1pWitness 2 u (Metric.ball x₀ s)) (k : ℝ) :
    MemW1pWitness 2 (positivePartSub u k) (Metric.ball x₀ s) := by
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball x₀ s)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  exact hw.posPartSub isOpen_ball (by norm_num) k

@[simp] theorem MemW1pWitness.posPartSubOnBall_weakGrad
    {u : E → ℝ} {x₀ : E} {s : ℝ} (hw : MemW1pWitness 2 u (Metric.ball x₀ s)) (k : ℝ) :
    (hw.posPartSubOnBall k).weakGrad = fun x => if k < u x then hw.weakGrad x else 0 := by
  simp only [posPartSubOnBall, posPartSub_weakGrad]

theorem deGiorgiCutoffTest_memW01p_of_truncWitness
    {Ω : Set E} [IsFiniteMeasure (volume.restrict Ω)]
    (hΩ : IsOpen Ω)
    {u η : E → ℝ} {k : ℝ}
    (hw_trunc : MemW1pWitness 2 (positivePartSub u k) Ω)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    {C₀ C₁ : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hη_bound : ∀ x, |η x| ≤ C₀)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ C₁)
    (hη_comp : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ Ω) :
    MemW01p 2 (deGiorgiCutoffTestGeneral η u k) Ω := by
  let hwη :=
    hw_trunc.mulSmoothBounded hΩ hη
      (C₀ := C₀) (C₁ := C₁) hC₀ hC₁ hη_bound hη_grad_bound
  let hwηθ : MemW1pWitness 2 (deGiorgiCutoffTestGeneral η u k) Ω :=
    hwη.mulSmoothBounded hΩ hη
      (C₀ := C₀) (C₁ := C₁) hC₀ hC₁ hη_bound hη_grad_bound
  exact hwηθ.memW01p_of_hasCompactSupport (by simp) hΩ
    (deGiorgiCutoffTestGeneral_hasCompactSupport hη_comp)
    (deGiorgiCutoffTestGeneral_tsupport_subset hη_sub)

/-- General cutoff admissibility theorem, parameterized by a positive-part
witness theorem. This packages the reusable cutoff argument while keeping the
localization argument in
`memW01p_of_memW1p_of_tsupport_subset`. -/
theorem deGiorgiCutoffTest_memW01p_of_posPart
    {Ω : Set E} [IsFiniteMeasure (volume.restrict Ω)]
    (hΩ : IsOpen Ω)
    {u η : E → ℝ}
    (hw : MemW1pWitness 2 u Ω)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    {C₀ C₁ : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hη_bound : ∀ x, |η x| ≤ C₀)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ C₁)
    (hη_comp : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ Ω)
    (k : ℝ)
    (hpos :
      ∀ {v : E → ℝ},
        MemW1pWitness 2 v Ω →
          MemW1pWitness 2 (fun x => max (v x) 0) Ω) :
    MemW01p 2 (deGiorgiCutoffTestGeneral η u k) Ω := by
  exact deGiorgiCutoffTest_memW01p_of_truncWitness hΩ (hpos (hw.subConst hΩ k))
    hη hC₀ hC₁ hη_bound hη_grad_bound hη_comp hη_sub

/-- The cutoff is admissible without prescribing a smooth approximation. -/
theorem deGiorgiCutoffTest_memW01p
    {Ω : Set E} [IsFiniteMeasure (volume.restrict Ω)]
    (hΩ : IsOpen Ω)
    {u η : E → ℝ}
    (hw : MemW1pWitness 2 u Ω)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    {C₀ C₁ : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hη_bound : ∀ x, |η x| ≤ C₀)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ C₁)
    (hη_comp : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ Ω)
    (k : ℝ) :
    MemW01p 2 (deGiorgiCutoffTestGeneral η u k) Ω := by
  exact deGiorgiCutoffTest_memW01p_of_truncWitness hΩ (hw.posPartSub hΩ (by norm_num) k)
    hη hC₀ hC₁ hη_bound hη_grad_bound hη_comp hη_sub

@[deprecated_arg happroxShift _happroxShift (since := "2026-12-16")]
theorem deGiorgiCutoffTest_memW01p_of_posPartApprox
    {Ω : Set E} [IsFiniteMeasure (volume.restrict Ω)]
    (hΩ : IsOpen Ω)
    {u η : E → ℝ}
    (hw : MemW1pWitness 2 u Ω)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    {C₀ C₁ : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hη_bound : ∀ x, |η x| ≤ C₀)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ C₁)
    (hη_comp : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ Ω)
    (k : ℝ)
    (_happroxShift : HasW1pApproximation Ω (fun x => u x - k) hw.weakGrad 2) :
    MemW01p 2 (deGiorgiCutoffTestGeneral η u k) Ω := by
  exact deGiorgiCutoffTest_memW01p hΩ hw hη hC₀ hC₁ hη_bound hη_grad_bound hη_comp hη_sub k

/-- Ball version of generalized cutoff admissibility. This avoids any
dependence on the legacy `Cutoff` structure. -/
theorem deGiorgiCutoffTest_memW01p_on_ball_of_ballPosPart
    {u η : E → ℝ} {x₀ : E} {s Cη : ℝ}
    (_hs : 0 < s)
    (hw : MemW1pWitness 2 u (Metric.ball x₀ s))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hCη : 0 ≤ Cη)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball x₀ s)
    (k : ℝ)
    (hposBall :
      ∀ {v : E → ℝ},
        MemW1pWitness 2 v (Metric.ball x₀ s) →
          MemW1pWitness 2 (fun x => max (v x) 0) (Metric.ball x₀ s)) :
    MemW01p 2 (deGiorgiCutoffTestGeneral η u k) (Metric.ball x₀ s) := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball x₀ s)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  exact deGiorgiCutoffTest_memW01p_of_posPart isOpen_ball hw hη (by norm_num) hCη
    hη_bound hη_grad_bound (hasCompactSupport_of_tsupport_subset_ball hη_sub_ball)
    hη_sub_ball k hposBall

theorem deGiorgiCutoffTest_memW01p_on_ball
    {u η : E → ℝ} {x₀ : E} {s Cη : ℝ}
    (hw : MemW1pWitness 2 u (Metric.ball x₀ s))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hCη : 0 ≤ Cη)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball x₀ s)
    (k : ℝ) :
    MemW01p 2 (deGiorgiCutoffTestGeneral η u k) (Metric.ball x₀ s) := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball x₀ s)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  exact deGiorgiCutoffTest_memW01p_of_truncWitness isOpen_ball (hw.posPartSubOnBall k)
    hη (by norm_num) hCη hη_bound hη_grad_bound
    (hasCompactSupport_of_tsupport_subset_ball hη_sub_ball) hη_sub_ball

@[deprecated_arg happroxBallShift _happroxBallShift (since := "2026-12-16")]
theorem deGiorgiCutoffTest_memW01p_on_ball_of_ballPosPartApprox
    {u η : E → ℝ} {x₀ : E} {s Cη : ℝ}
    (_hs : 0 < s)
    (hw : MemW1pWitness 2 u (Metric.ball x₀ s))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hCη : 0 ≤ Cη)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball x₀ s)
    (k : ℝ)
    (_happroxBallShift :
      HasW1pApproximation (Metric.ball x₀ s) (fun x => u x - k) hw.weakGrad 2) :
    MemW01p 2 (deGiorgiCutoffTestGeneral η u k) (Metric.ball x₀ s) := by
  exact deGiorgiCutoffTest_memW01p_on_ball hw hη hη_bound hCη hη_grad_bound hη_sub_ball k

@[deprecated_arg happroxBallShift _happroxBallShift (since := "2026-12-16")]
noncomputable def positivePartSubMemW1pWitnessOnBall
    {u : E → ℝ} {x₀ : E} {s : ℝ}
    (_hs : 0 < s)
    (hw : MemW1pWitness 2 u (Metric.ball x₀ s))
    (k : ℝ)
    (_happroxBallShift :
      HasW1pApproximation (Metric.ball x₀ s) (fun x => u x - k) hw.weakGrad 2) :
    MemW1pWitness 2 (positivePartSub u k) (Metric.ball x₀ s) := by
  exact hw.posPartSubOnBall k

end CutoffAdmissibility

end DeGiorgi
