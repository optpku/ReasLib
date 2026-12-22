/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Constraints.ActiveGradient
public import Mathlib.Analysis.Calculus.TangentCone.Defs
import Mathlib.Analysis.Calculus.TangentCone.Seq
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Tangent directions for inequality constraints

At a feasible point of a finite differentiable system `0 ≤ c i x`, linear independence
of the active gradients implies that every direction with nonnegative active directional
derivatives belongs to the positive tangent cone. The proof tilts the direction to make
the active derivatives strictly positive, takes sufficiently short feasible steps,
and lets the tilt tend to zero.

## References

* Charles R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 9.
-/

public section

noncomputable section

universe u v

open scoped Topology
open Filter

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {ι : Type v} [Fintype ι]

namespace ConstraintQualification

omit [Fintype ι] in
/-- The active derivative of the tilted correction direction is the
active derivative of `y` shifted by the tilt parameter. -/
private lemma activeGradient_pairing_tiltedCorrection
    (c : ι → H → ℝ) (fStar : H) {y u : H}
    (hu : ∀ i : ActiveSet.Index c fStar, inner ℝ (gradient (c i.1) fStar) u = 1)
    (i : ActiveSet.Index c fStar) (δ : ℝ) :
    inner ℝ (gradient (c i.1) fStar) (y + δ • u) =
      inner ℝ (gradient (c i.1) fStar) y + δ := by
  -- Expanding the inner product along the tilted direction isolates the unit correction term.
  calc
    inner ℝ (gradient (c i.1) fStar) (y + δ • u)
        = inner ℝ (gradient (c i.1) fStar) y +
            inner ℝ (gradient (c i.1) fStar) (δ • u) := by
          rw [inner_add_right]
    _ = inner ℝ (gradient (c i.1) fStar) y +
          δ * inner ℝ (gradient (c i.1) fStar) u := by
          rw [inner_smul_right]
    _ = inner ℝ (gradient (c i.1) fStar) y + δ := by rw [hu i, mul_one]

omit [CompleteSpace H] in
/-- Along a tilt parameter `δ ∈ [0, 1]`, the corrected direction stays
uniformly bounded by the norms of `y` and `u`. -/
private lemma norm_tiltedCorrection_le
    {y u : H} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ‖y + δ • u‖ ≤ ‖y‖ + ‖u‖ := by
  -- The tilt contributes at most one copy of `‖u‖` because `δ` stays in `[0, 1]`.
  calc
    ‖y + δ • u‖ ≤ ‖y‖ + ‖δ • u‖ := norm_add_le _ _
    _ = ‖y‖ + |δ| * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ = ‖y‖ + δ * ‖u‖ := by simp [abs_of_nonneg hδ0]
    _ ≤ ‖y‖ + ‖u‖ := by
          gcongr
          nlinarith [norm_nonneg u]

omit [Fintype ι] in
/-- Differentiability at the base point bounds the active constraint's linearization error
along the ray in direction `z` by `ε * |t| * ‖z‖` for sufficiently small `t`. -/
private lemma activeConstraint_rayLinearization
    (c : ι → H → ℝ) (fStar : H) (i : ActiveSet.Index c fStar)
    (hc : DifferentiableAt ℝ (c i.1) fStar) (z : H) :
    ∀ ⦃ε : ℝ⦄, 0 < ε →
      ∃ η > 0, ∀ ⦃t : ℝ⦄, |t| < η →
        |c i.1 (fStar + t • z) - t * inner ℝ (gradient (c i.1) fStar) z| ≤
          ε * |t| * ‖z‖ := by
  have hLittle :
      (fun h : H ↦ c i.1 (fStar + h) - c i.1 fStar -
        inner ℝ (gradient (c i.1) fStar) h) =o[𝓝 (0 : H)] fun h ↦ h := by
    -- Rewrite differentiability at `fStar` as the standard little-o remainder estimate.
    exact (hasGradientAt_iff_isLittleO_nhds_zero).1 hc.hasGradientAt
  have hRay :
      (fun t : ℝ ↦ c i.1 (fStar + t • z) - c i.1 fStar -
        inner ℝ (gradient (c i.1) fStar) (t • z)) =o[𝓝 (0 : ℝ)] fun t ↦ t • z := by
    -- Compose the Fréchet remainder estimate with the scalar ray `t ↦ t • z`.
    have htz : Tendsto (fun t : ℝ ↦ t • z) (𝓝 (0 : ℝ)) (𝓝 (0 : H)) := by
      simpa using
        (tendsto_id.smul_const z : Tendsto (fun t : ℝ ↦ t • z) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) • z)))
    simpa [Function.comp_def] using hLittle.comp_tendsto htz
  intro ε hε
  have hBound := hRay.bound hε
  rcases Metric.eventually_nhds_iff.1 hBound with ⟨η, hη, hηball⟩
  refine ⟨η, hη, ?_⟩
  intro t ht
  have hball := hηball (y := t) (by simpa [dist_eq_norm, Real.norm_eq_abs] using ht)
  -- Rewriting the one-dimensional remainder estimate gives the explicit ray inequality.
  simpa [show c i.1 fStar = 0 from i.2, inner_smul_right, norm_smul, Real.norm_eq_abs, sub_eq_add_neg, mul_assoc] using hball

omit [CompleteSpace H] in
/-- Every inactive constraint stays strictly feasible in one common
neighborhood of `fStar`. -/
private lemma exists_inactiveConstraintNeighborhood
    (c : ι → H → ℝ) (fStar : H)
    (hfStar : ∀ i, 0 ≤ c i fStar)
    (hc : ∀ i, DifferentiableAt ℝ (c i) fStar) :
    ∃ ρ > 0, ∀ ⦃h : H⦄, ‖h‖ < ρ → ∀ i, c i fStar ≠ 0 → 0 < c i (fStar + h) := by
  have hEventually :
      ∀ᶠ h : H in 𝓝 (0 : H), ∀ i, c i fStar ≠ 0 → 0 < c i (fStar + h) := by
    refine Filter.eventually_all.2 ?_
    intro i
    by_cases hactive : c i fStar = 0
    · exact Filter.Eventually.of_forall fun _ hi ↦ False.elim (hi hactive)
    · have hpos : 0 < c i fStar := lt_of_le_of_ne (hfStar i) (Ne.symm hactive)
      have hcont :
          ContinuousAt (fun h : H ↦ c i (fStar + h)) (0 : H) := by
        -- Shift continuity of `c i` at `fStar` to continuity of the translated map at `0`.
        have hadd : ContinuousAt (fun h : H ↦ fStar + h) (0 : H) := by
          convert
            (continuousAt_const.add continuousAt_id :
              ContinuousAt ((fun _ : H ↦ fStar) + id) (0 : H)) using 1
          funext h
          simp [Pi.add_apply]
        have hci : ContinuousAt (c i) (fStar + (0 : H)) := by
          simpa using (hc i).continuousAt
        exact hci.comp hadd
      have hposEvent : ∀ᶠ h in 𝓝 (0 : H), 0 < c i (fStar + h) := by
        have : Set.Ioi (0 : ℝ) ∈ 𝓝 (c i (fStar + (0 : H))) := by
          simpa using (Ioi_mem_nhds hpos : Set.Ioi (0 : ℝ) ∈ 𝓝 (c i fStar))
        exact hcont.eventually_mem this
      exact hposEvent.mono fun _ hh _ ↦ hh
  rcases Metric.eventually_nhds_iff.1 hEventually with ⟨ρ, hρ, hρball⟩
  refine ⟨ρ, hρ, ?_⟩
  intro h hh i hi
  exact hρball (y := h) (by simpa [dist_eq_norm] using hh) i hi

omit [CompleteSpace H] in
/-- A positive `ℝ≥0` inverse rescales a real ray back to its direction. -/
private lemma nnrealInv_smul_realRay {t : ℝ} (ht : 0 < t) (z : H) :
    ((⟨t, le_of_lt ht⟩ : NNReal)⁻¹) • (t • z) = z := by
  -- All `ℝ≥0` coercion bookkeeping is confined to this one normalization lemma.
  have htnn : (⟨t, le_of_lt ht⟩ : NNReal) ≠ 0 := by
    simp [ht.ne']
  simpa [NNReal.smul_def] using (inv_smul_smul₀ htnn z)

/-- For each fixed tilt `δ`, one can choose a positive scale so that the
tilted ray stays feasible for every constraint. -/
private lemma exists_feasibleScaleForTilt
    (c : ι → H → ℝ) (fStar : H)
    (hfStar : ∀ i, 0 ≤ c i fStar)
    (hc : ∀ i, DifferentiableAt ℝ (c i) fStar)
    {y u : H}
    (hu : ∀ i : ActiveSet.Index c fStar, inner ℝ (gradient (c i.1) fStar) u = 1)
    (hy : ∀ i : ActiveSet.Index c fStar, 0 ≤ inner ℝ (gradient (c i.1) fStar) y)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ t : ℝ, 0 < t ∧ t ≤ δ ∧ ∀ i, 0 ≤ c i (fStar + t • (y + δ • u)) := by
  let z : H := y + δ • u
  let B : ℝ := ‖y‖ + ‖u‖ + 1
  let ε : ℝ := δ / (2 * B)
  have hBpos : 0 < B := by
    -- The global bound `B` is strictly positive because it contains an extra `+ 1`.
    dsimp [B]
    positivity
  have hzB : ‖z‖ ≤ B := by
    -- The tilted directions stay uniformly bounded as `δ` ranges in `(0, 1]`.
    have hnorm := norm_tiltedCorrection_le (y := y) (u := u) hδ0.le hδ1
    dsimp [z, B]
    linarith
  have hεpos : 0 < ε := by
    -- The active linearization tolerance is chosen from `δ` and the global bound `B`.
    dsimp [ε]
    positivity
  have hActiveEvent :
      ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
        ∀ i : ActiveSet.Index c fStar,
          |c i.1 (fStar + t • z) - t * inner ℝ (gradient (c i.1) fStar) z| ≤
            ε * |t| * ‖z‖ := by
    refine Filter.eventually_all.2 ?_
    intro i
    rcases activeConstraint_rayLinearization c fStar i (hc i.1) z hεpos with ⟨η, hη, hηbound⟩
    exact Metric.eventually_nhds_iff.2 ⟨η, hη, fun t ht ↦
      hηbound (t := t) (by simpa [dist_eq_norm, Real.norm_eq_abs] using ht)⟩
  rcases Metric.eventually_nhds_iff.1 hActiveEvent with ⟨ηA, hηA, hηAall⟩
  obtain ⟨ρ, hρ, hInactive⟩ := exists_inactiveConstraintNeighborhood c fStar hfStar hc
  let t : ℝ := min (δ / 2) (min (ηA / 2) (ρ / (2 * B)))
  have ht_pos : 0 < t := by
    -- The chosen scale is the half-minimum of the active and inactive admissible radii.
    dsimp [t]
    positivity
  have ht_le_delta : t ≤ δ := by
    -- The scale is at most the original tilt parameter.
    have hhalf : δ / 2 ≤ δ := by nlinarith
    exact (min_le_left _ _).trans hhalf
  refine ⟨t, ht_pos, ht_le_delta, ?_⟩
  intro i
  by_cases hi : c i fStar = 0
  · let iA : ActiveSet.Index c fStar := ⟨i, hi⟩
    have ht_etaA : t < ηA := by
      have ht_half : t ≤ ηA / 2 := by
        exact (min_le_right _ _).trans (min_le_left _ _)
      nlinarith
    have hrem :=
      hηAall (y := t) (by simpa [dist_eq_norm, Real.norm_eq_abs, abs_of_pos ht_pos] using ht_etaA) iA
    have hpair :
        δ ≤ inner ℝ (gradient (c iA.1) fStar) z := by
      -- The tilt adds `δ` to the active directional derivative.
      have hpairEq :
          inner ℝ (gradient (c iA.1) fStar) z =
            inner ℝ (gradient (c iA.1) fStar) y + δ := by
        simpa [z] using
          activeGradient_pairing_tiltedCorrection (c := c) (fStar := fStar) (y := y) hu iA δ
      nlinarith [hy iA, hpairEq]
    have hεz : ε * ‖z‖ ≤ δ / 2 := by
      -- The error term is at most half of the linear gain coming from the tilt.
      have hscale :
          ε * ‖z‖ ≤ ε * B := mul_le_mul_of_nonneg_left hzB hεpos.le
      have hBne : B ≠ 0 := ne_of_gt hBpos
      calc
        ε * ‖z‖ ≤ ε * B := hscale
        _ = δ / 2 := by
          dsimp [ε]
          field_simp [hBne]
    have herror : ε * t * ‖z‖ ≤ (δ / 2) * t := by
      have := mul_le_mul_of_nonneg_right hεz ht_pos.le
      simpa [mul_assoc, mul_left_comm, mul_comm] using this
    have hrem' :
        |c i (fStar + t • z) - t * inner ℝ (gradient (c i) fStar) z| ≤ ε * t * ‖z‖ := by
      simpa [iA, ε, abs_of_pos ht_pos] using hrem
    -- The active linear term dominates the remainder, so the constraint stays nonnegative.
    have hleft := (abs_le.mp hrem').1
    nlinarith
  · have ht_rho : t ≤ ρ / (2 * B) := by
      -- The inactive branch uses the `ρ / (2B)` part of the minimum.
      exact (min_le_right _ _).trans (min_le_right _ _)
    have hρz : (ρ / (2 * B)) * ‖z‖ ≤ ρ / 2 := by
      -- The bound `‖z‖ ≤ B` converts the inactive radius into a bound on `‖t • z‖`.
      have hscale :
          (ρ / (2 * B)) * ‖z‖ ≤ (ρ / (2 * B)) * B := by
        have hcoeff : 0 ≤ ρ / (2 * B) := by positivity
        exact mul_le_mul_of_nonneg_left hzB hcoeff
      have hBne : B ≠ 0 := ne_of_gt hBpos
      calc
        (ρ / (2 * B)) * ‖z‖ ≤ (ρ / (2 * B)) * B := hscale
        _ = ρ / 2 := by
          field_simp [hBne]
    have hsmall : ‖t • z‖ < ρ := by
      have hnorm_le : ‖t • z‖ ≤ ρ / 2 := by
        have hscale := mul_le_mul_of_nonneg_right ht_rho (norm_nonneg z)
        simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_pos.le, mul_comm, mul_left_comm,
          mul_assoc] using hscale.trans hρz
      nlinarith
    -- Inactive constraints stay strictly positive inside the common neighborhood.
    exact (hInactive hsmall i hi).le

/-- At a feasible point where the constraints are differentiable and LICQ holds, every
direction with nonnegative active directional derivatives lies in the positive tangent cone to
the feasible set. -/
lemma linearizedFeasibleDirection_mem_posTangentCone
    (c : ι → H → ℝ) (fStar : H)
    (hfStar : ∀ i, 0 ≤ c i fStar)
    (hc : ∀ i, DifferentiableAt ℝ (c i) fStar)
    (hregular : ConstraintQualification.IsRegularPoint c fStar)
    {y : H}
    (hy : ∀ i : ActiveSet.Index c fStar, 0 ≤ inner ℝ (gradient (c i.1) fStar) y) :
    y ∈ posTangentConeAt {f | ∀ i, 0 ≤ c i f} fStar := by
  classical
  obtain ⟨u, hu⟩ := exists_activeUnitCorrectionDirection c fStar hregular
  have hnorm :
      ∀ ⦃δ : ℝ⦄, 0 ≤ δ → δ ≤ 1 → ‖y + δ • u‖ ≤ ‖y‖ + ‖u‖ := by
    intro δ hδ0 hδ1
    -- The tilted directions remain uniformly bounded while `δ` ranges in `[0, 1]`.
    exact norm_tiltedCorrection_le hδ0 hδ1
  let δSeq : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)⁻¹
  have hδ_pos : ∀ n, 0 < δSeq n := by
    intro n
    dsimp [δSeq]
    positivity
  have hδ_le_one : ∀ n, δSeq n ≤ 1 := by
    intro n
    dsimp [δSeq]
    have hden_nat : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
    have hden : (1 : ℝ) ≤ n + 1 := by exact_mod_cast hden_nat
    exact inv_le_one_of_one_le₀ hden
  choose t ht_pos ht_le hfeas using fun n ↦
    exists_feasibleScaleForTilt c fStar hfStar hc hu hy (hδ_pos n) (hδ_le_one n)
  let d : ℕ → H := fun n ↦ t n • (y + δSeq n • u)
  have hδ_tendsto : Tendsto δSeq atTop (𝓝 (0 : ℝ)) := by
    simpa [δSeq] using (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ ↦ 1 / (n + 1 : ℝ)) atTop (𝓝 0))
  have hd_tendsto : Tendsto d atTop (𝓝 (0 : H)) := by
    let B : ℝ := ‖y‖ + ‖u‖ + 1
    have hB_nonneg : 0 ≤ B := by
      dsimp [B]
      positivity
    have hBound :
        ∀ n, ‖d n‖ ≤ δSeq n * B := by
      intro n
      have hnormBound :
          ‖y + δSeq n • u‖ ≤ B := by
        have hnorm' := hnorm (δ := δSeq n) (hδ_pos n).le (hδ_le_one n)
        dsimp [B]
        linarith
      calc
        ‖d n‖ = ‖t n • (y + δSeq n • u)‖ := by
          rfl
        _ = t n * ‖y + δSeq n • u‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ht_pos n).le]
        _ ≤ t n * B := mul_le_mul_of_nonneg_left hnormBound (ht_pos n).le
        _ ≤ δSeq n * B := mul_le_mul_of_nonneg_right (ht_le n) hB_nonneg
    have hUpper : Tendsto (fun n ↦ δSeq n * B) atTop (𝓝 (0 : ℝ)) := by
      simpa using hδ_tendsto.mul tendsto_const_nhds
    -- The feasible increments go to zero because their norms are squeezed by `δₙ B`.
    exact squeeze_zero_norm hBound hUpper
  have hds :
      ∀ᶠ n in atTop, fStar + d n ∈ {f | ∀ i, 0 ≤ c i f} := by
    refine Filter.Eventually.of_forall ?_
    intro n
    simpa [d] using hfeas n
  have hScaled :
      Tendsto
        (fun n ↦ ((⟨t n, le_of_lt (ht_pos n)⟩ : NNReal)⁻¹) • d n)
        atTop (𝓝 y) := by
    have hδu :
        Tendsto (fun n ↦ δSeq n • u) atTop (𝓝 (0 : H)) := by
      simpa using hδ_tendsto.smul_const u
    have htilt_tendsto : Tendsto (fun n ↦ y + δSeq n • u) atTop (𝓝 y) := by
      simpa using
        (tendsto_const_nhds.add hδu :
          Tendsto (fun n : ℕ ↦ y + δSeq n • u) atTop (𝓝 (y + 0)))
    refine Tendsto.congr' ?_ htilt_tendsto
    refine Filter.Eventually.of_forall ?_
    intro n
    simpa [d] using (nnrealInv_smul_realRay (ht_pos n) (y + δSeq n • u)).symm
  -- The fixed tilts `δₙ = 1 / (n + 1)` and the corresponding feasible scales `tₙ`
  -- give the required sequence of rescaled feasible increments.
  change y ∈ tangentConeAt NNReal {f | ∀ i, 0 ≤ c i f} fStar
  exact mem_tangentConeAt_of_seq atTop
    (fun n ↦ ((⟨t n, le_of_lt (ht_pos n)⟩ : NNReal)⁻¹))
    d hd_tendsto hds hScaled

end ConstraintQualification
