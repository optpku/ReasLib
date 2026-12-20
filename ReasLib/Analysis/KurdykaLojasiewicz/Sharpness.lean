/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Semicontinuity.Defs
public import ReasLib.Analysis.Calculus.Subdifferential.Limiting.InnerProduct.EReal
public import ReasLib.Analysis.Convex.ProperFunction
public import ReasLib.Analysis.KurdykaLojasiewicz.Desingularizer
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Sharpness after Kurdyka–Łojasiewicz reparameterization

The reparameterized objective applies a desingularizer to finite gaps in
the half-open level window above a reference value and takes value
`⊤` elsewhere. On the strict positive window, dividing a limiting
subgradient of the reparameterized objective by the derivative of the
desingularizer gives a limiting subgradient of the original objective.

For a proper lower semicontinuous Euclidean objective, a
Kurdyka–Łojasiewicz bound near a critical base point therefore gives a
unit lower bound on the limiting slope of the reparameterized objective
on the strict window.
-/

public section

open Filter Set
open scoped Topology RealInnerProductSpace

namespace KurdykaLojasiewicz

open Subdifferential

/-- The strict real level window with extended
height `η` is open. -/
private lemma isOpenStrictWindow (η : EReal) : IsOpen {s : ℝ | 0 < s ∧ (s : EReal) < η} := by
  -- Intersect the positive ray with the pullback of the upper ray in `EReal`.
  exact isOpen_Ioi.inter (isOpen_Iio.preimage continuous_coe_real_ereal)

/-- A differentiable concave scalar function is
bounded above by its tangent on the entire concavity set. -/
private lemma leConcaveTangent {S : Set ℝ} {φ : ℝ → ℝ} {s t a : ℝ}
    (hc : ConcaveOn ℝ S φ) (hs : s ∈ S) (ht : t ∈ S) (hd : HasDerivAt φ a s) :
    φ t ≤ φ s + a * (t - s) := by
  -- Use the appropriate secant inequality on each side of the tangent point.
  rcases lt_trichotomy s t with hst | rfl | hts
  · have h := hc.slope_le_of_hasDerivAt hs ht hst hd
    rw [slope_fun_def_field, div_le_iff₀ (sub_pos.mpr hst)] at h
    linarith only [h]
  · rw [sub_self, mul_zero, add_zero]
  · have h := hc.le_slope_of_hasDerivAt ht hs hts hd
    rw [slope_fun_def_field, le_div_iff₀ (sub_pos.mpr hts)] at h
    linarith only [h]

/-- The scalar gap obtained by subtracting the real reference level `c` from
the real conversion of the lifted objective value. -/
@[expose] noncomputable def levelGap {E : Type*} (σ : E → WithTop ℝ) (c : ℝ) (z : E) : ℝ :=
  EReal.toReal (WithBot.some (σ z)) - c

/-- The objective with its values reparameterized
on the half-open level window above `c`, and set to `⊤` off that window. -/
@[expose] noncomputable def reparametrizeAbove {E : Type*} (σ : E → WithTop ℝ) (c : ℝ) (η : EReal)
    (φ : ℝ → ℝ) (z : E) : EReal :=
  if σ z < ⊤ ∧ 0 ≤ levelGap σ c z ∧ (levelGap σ c z : EReal) < η
  then (φ (levelGap σ c z) : EReal) else ⊤

/-- The reparameterized value is finite exactly when the original value is
finite and its gap lies in the half-open scalar window. -/
theorem reparametrizeAbove_lt_top_iff {E : Type*} {σ : E → WithTop ℝ} {c : ℝ}
    {η : EReal} {φ : ℝ → ℝ} {z : E} :
    reparametrizeAbove σ c η φ z < ⊤ ↔ σ z < ⊤ ∧ 0 ≤ levelGap σ c z ∧
      (levelGap σ c z : EReal) < η := by
  -- The inactive branch is infinite, while the active branch is a real coercion.
  unfold reparametrizeAbove
  split
  · rename_i h
    exact iff_of_true (EReal.coe_lt_top _) h
  · rename_i h
    exact iff_of_false (lt_irrefl _) h

/-- At every finite reparameterized value the
guarded objective agrees with the scalar composition. -/
theorem reparametrizeAbove_eq_coe {E : Type*} {σ : E → WithTop ℝ} {c : ℝ}
    {η : EReal} {φ : ℝ → ℝ} {z : E} (hz : reparametrizeAbove σ c η φ z < ⊤) :
    reparametrizeAbove σ c η φ z = (φ (levelGap σ c z) : EReal) := by
  -- Finiteness selects the active branch.
  exact ite_eq_left (reparametrizeAbove_lt_top_iff.mp hz)

/-- The lifted value of a finite objective is a
real coercion. -/
private lemma lift_eq_coe_toReal {v : WithTop ℝ} (hv : v < ⊤) :
    (WithBot.some v : EReal) = (EReal.toReal (WithBot.some v) : EReal) := by
  -- The lift never hits `⊥`, and finiteness rules out `⊤`.
  have htop : (WithBot.some v : EReal) < ⊤ := WithBot.coe_lt_coe.mpr hv
  exact (EReal.coe_toReal htop.ne WithBot.coe_ne_bot).symm

/-- At a finite point in the strict window, a
Fréchet subgradient of the guarded reparameterization pulls back by the reciprocal derivative. -/
private lemma invSmulMemFrechetOfReparametrizeAbove {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {σ : E → WithTop ℝ} {c : ℝ} {η : EReal} {φ : ℝ → ℝ}
    (hφ : IsDesingularizingOn η φ) {y w : E} (hLsc : LowerSemicontinuousAt σ y)
    (hy : σ y < ⊤) (hs : 0 < levelGap σ c y) (hsη : (levelGap σ c y : EReal) < η)
    (hw : w ∈ Subdifferential.frechet (reparametrizeAbove σ c η φ) y) :
    (deriv φ (levelGap σ c y))⁻¹ • w ∈ Subdifferential.frechet (WithBot.some ∘ σ) y := by
  let s := levelGap σ c y
  let a := deriv φ s
  have ha : 0 < a := hφ.deriv_pos hs hsη
  have hderiv : HasDerivAt φ a s := (differentiableAt_of_deriv_ne_zero ha.ne').hasDerivAt
  have hyR := reparametrizeAbove_eq_coe (mem_frechet_iff.mp hw).2.1
  have hyReal : ((WithBot.some ∘ σ) y) = (EReal.toReal (WithBot.some (σ y)) : EReal) :=
    lift_eq_coe_toReal hy
  -- Lower semicontinuity rules out finite nearby values below the reference level.
  have hlow : (c : WithTop ℝ) < σ y := by
    apply WithBot.coe_lt_coe.mp
    have h := EReal.coe_lt_coe_iff.mpr (sub_pos.mp hs)
    exact h.trans_eq hyReal.symm
  have hnear := lowerSemicontinuousAt_iff.mp hLsc _ hlow
  -- Pull back the affine support, using an error scaled by the positive derivative.
  refine mem_frechet_iff.mpr ⟨WithBot.coe_ne_bot, WithBot.coe_lt_coe.mpr hy, fun ε hε ↦ ?_⟩
  let A := fun z : E ↦ ⟪a⁻¹ • w, z - y⟫ - ε * ‖z - y‖
  have hsupport := (mem_frechet_iff.mp hw).2.2 (a * ε) (mul_pos ha hε)
  have hcont : Continuous (fun z ↦ s + A z) := by
    dsimp only [A]
    fun_prop
  have hA : Tendsto (fun z ↦ s + A z) (𝓝 y) (𝓝 s) := by
    simpa only [A, sub_self, inner_zero_right, norm_zero, mul_zero, sub_zero, add_zero] using
      hcont.continuousAt.tendsto (x := y)
  have hcap := (EReal.tendsto_coe.mpr hA).eventually (Iio_mem_nhds hsη)
  filter_upwards [hnear, hsupport, hcap] with z hzLower hzSupport hzCap
  by_cases hz : σ z < ⊤
  · have hzReal := lift_eq_coe_toReal hz
    have ht : 0 < levelGap σ c z := by
      have h : (c : EReal) < WithBot.some (σ z) := WithBot.coe_lt_coe.mpr hzLower
      rw [hzReal, EReal.coe_lt_coe_iff] at h
      exact sub_pos.mpr h
    have hshift : EReal.toReal (WithBot.some (σ y)) + A z = s + A z + c := by
      dsimp only [s, levelGap]
      ring
    have hgoal : s + A z ≤ levelGap σ c z := by
      by_cases htη : (levelGap σ c z : EReal) < η
      · -- On the active branch the concave tangent bounds the reparameterized value.
        have hzR := reparametrizeAbove_eq_coe
          ((reparametrizeAbove_lt_top_iff (φ := φ)).mpr ⟨hz, ht.le, htη⟩)
        rw [hyR, hzR, ← EReal.coe_add, EReal.coe_le_coe_iff] at hzSupport
        have htangent := leConcaveTangent hφ.2.2.2.1 ⟨hs.le, hsη⟩ ⟨ht.le, htη⟩ hderiv
        have hscaled : a * A z = ⟪w, z - y⟫ - (a * ε) * ‖z - y‖ := by
          dsimp only [A]
          rw [real_inner_smul_left, mul_sub, ← mul_assoc, mul_inv_cancel₀ ha.ne',
            one_mul, mul_assoc]
        have hle : a * (s + A z) ≤ a * levelGap σ c z := by
          rw [mul_add, hscaled]
          linarith only [hzSupport, htangent]
        exact le_of_mul_le_mul_left hle ha
      · -- Above the cutoff, the original gap already exceeds the candidate support.
        exact EReal.coe_le_coe_iff.mp (hzCap.le.trans (le_of_not_gt htη))
    have hreal := add_le_add_left hgoal c
    simp only [← hshift, levelGap, sub_add_cancel] at hreal
    have hleft := congrArg (fun value : EReal ↦ value + (A z : EReal)) hyReal
    have hcast := EReal.coe_le_coe_iff.mpr hreal
    rw [EReal.coe_add] at hcast
    exact (hleft.le.trans hcast).trans_eq hzReal.symm
  · -- Infinite original values satisfy every finite affine lower support.
    have hzTop : σ z = ⊤ := top_le_iff.mp (le_of_not_gt hz)
    exact le_top.trans_eq (congrArg WithBot.some hzTop).symm

/-- At a finite point in the strict window, a
limiting subgradient of the guarded reparameterization pulls back by the reciprocal derivative. -/
theorem inv_smul_mem_limiting_of_reparametrizeAbove {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {σ : E → WithTop ℝ} {c : ℝ} {η : EReal} {φ : ℝ → ℝ}
    (hφ : IsDesingularizingOn η φ) (hLsc : LowerSemicontinuous σ) {y w : E}
    (hy : σ y < ⊤) (hs : 0 < levelGap σ c y) (hsη : (levelGap σ c y : EReal) < η)
    (hw : w ∈ limiting (reparametrizeAbove σ c η φ) y) :
    (deriv φ (levelGap σ c y))⁻¹ • w ∈ limiting (WithBot.some ∘ σ) y := by
  obtain ⟨points, vectors, hFrechet, hPoints, hValues, hVectors⟩ := mem_limiting_iff.mp hw
  let r := levelGap σ c ∘ points
  let s := levelGap σ c y
  let g : E → EReal := WithBot.some ∘ σ
  -- Every approximant has a finite guarded value. Recover the original gap from its image.
  have hFinite k := reparametrizeAbove_lt_top_iff.mp (mem_frechet_iff.mp (hFrechet k)).2.1
  have hyR := reparametrizeAbove_eq_coe
    ((reparametrizeAbove_lt_top_iff (φ := φ)).mpr ⟨hy, hs.le, hsη⟩)
  have hImage : Tendsto (φ ∘ r) atTop (𝓝 (φ s)) := by
    apply EReal.tendsto_coe.mp
    rw [hyR] at hValues
    exact hValues.congr fun k ↦ reparametrizeAbove_eq_coe (mem_frechet_iff.mp (hFrechet k)).2.1
  have hGaps : Tendsto r atTop (𝓝 s) :=
    hφ.tendsto_of_tendsto_comp hs hsη (Eventually.of_forall fun k ↦ (hFinite k).2) hImage
  have hOriginal : Tendsto (g ∘ points) atTop (𝓝 (g y)) := by
    have hrebuild (z : E) (hz : σ z < ⊤) :
        g z = ((levelGap σ c z + c : ℝ) : EReal) := by
      simp only [levelGap, sub_add_cancel]
      exact lift_eq_coe_toReal hz
    rw [hrebuild y hy]
    exact (EReal.tendsto_coe.mpr (hGaps.add_const c)).congr
      fun k ↦ (hrebuild (points k) (hFinite k).1).symm
  -- Continuity of the derivative on the strict window preserves convergence after scaling.
  have hOpen := isOpenStrictWindow η
  have hsMem : s ∈ {t : ℝ | 0 < t ∧ (t : EReal) < η} := ⟨hs, hsη⟩
  have hDerivative := hφ.2.2.2.2.1.continuousOn_deriv_of_isOpen hOpen le_rfl
  have hDerivAt := (hDerivative s hsMem).continuousAt (hOpen.mem_nhds hsMem)
  have hInverse := (tendsto_inv₀ (hφ.deriv_pos hs hsη).ne').comp (hDerivAt.tendsto.comp hGaps)
  have hScaled : Tendsto (fun k ↦ (deriv φ (r k))⁻¹ • vectors k) atTop
      (𝓝 ((deriv φ s)⁻¹ • w)) := hInverse.smul hVectors
  -- Shift all three coordinates by the same index to stay in the strict window.
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hGaps.eventually (hOpen.mem_nhds hsMem))
  have hTail := tendsto_add_atTop_nat N
  refine mem_limiting_iff.mpr ⟨fun k ↦ points (k + N),
    fun k ↦ (deriv φ (r (k + N)))⁻¹ • vectors (k + N), ?_,
    hPoints.comp hTail, hOriginal.comp hTail, hScaled.comp hTail⟩
  intro k
  have hk := hN (k + N) (Nat.le_add_left N k)
  exact invSmulMemFrechetOfReparametrizeAbove hφ (hLsc (points (k + N)))
    (hFinite (k + N)).1 hk.1 hk.2 (hFrechet (k + N))

/-- A positive factor cancels reciprocal scaling
in the extended distance from zero. -/
private lemma ofReal_mul_edist_inv_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ} (ha : 0 < a) (w : E) :
    ENNReal.ofReal a * edist 0 (a⁻¹ • w) = edist 0 w := by
  -- Cancel the reciprocal at the level of the real norm before coercing to `ENNReal`.
  simp only [edist_dist, dist_zero_left, norm_smul_of_nonneg (inv_nonneg.mpr ha.le),
    ← ENNReal.ofReal_mul ha.le, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]

/-- At a critical base point of a proper lower semicontinuous objective, the
Kurdyka–Łojasiewicz inequality with `φ` gives a unit lower bound on the limiting
slope after reparameterization by `φ`. The reparameterized objective is finite
on the half-open level window within the effective domain, and the slope bound
holds in `U` on the strict level window. -/
theorem sharp_of_inequality {d : ℕ}
    (σ : EuclideanSpace ℝ (Fin d) → WithTop ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (hProper : WithTop.IsProper σ) (hLsc : LowerSemicontinuous σ)
    (hCritical : 0 ∈ Subdifferential.limitingOnDomain σ x₀)
    (η : EReal) (U : Set (EuclideanSpace ℝ (Fin d))) (φ : ℝ → ℝ)
    (hη : 0 < η) (hU : U ∈ 𝓝 x₀) (hφ : IsDesingularizingOn η φ) :
    let c := EReal.toReal (WithBot.some (σ x₀))
    let gap := levelGap σ c
    let reparametrized := reparametrizeAbove σ c η φ
    (∀ y ∈ U, σ y < ⊤ → 0 < gap y → (gap y : EReal) < η →
      1 ≤ ENNReal.ofReal (deriv φ (gap y)) *
        Metric.infEDist 0 (Subdifferential.limitingOnDomain σ y)) →
    ∀ y ∈ U, σ y < ⊤ → 0 < gap y → (gap y : EReal) < η →
      1 ≤ Metric.infEDist 0 (Subdifferential.limiting reparametrized y) := by
  intro c gap reparametrized hKL y hyU hy hs hsη
  -- Pull each limiting subgradient back to the original objective at the same point.
  refine Metric.le_infEDist.mpr fun w hw ↦ ?_
  have ha := hφ.deriv_pos hs hsη
  have hv := inv_smul_mem_limiting_of_reparametrizeAbove hφ hLsc hy hs hsη hw
  have hvDomain := Subdifferential.mem_limitingOnDomain_iff.mpr ⟨hy, hv⟩
  -- Apply the KL inequality to the pulled-back vector, then cancel the scaling.
  calc
    1 ≤ ENNReal.ofReal (deriv φ (gap y)) *
        Metric.infEDist 0 (Subdifferential.limitingOnDomain σ y) := hKL y hyU hy hs hsη
    _ ≤ ENNReal.ofReal (deriv φ (gap y)) * edist 0 ((deriv φ (gap y))⁻¹ • w) :=
      mul_le_mul_right (Metric.infEDist_le_edist_of_mem hvDomain) _
    _ = edist 0 w := ofReal_mul_edist_inv_smul ha w

end KurdykaLojasiewicz
