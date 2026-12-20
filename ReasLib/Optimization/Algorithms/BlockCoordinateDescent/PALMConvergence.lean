/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.KurdykaLojasiewicz.Limiting
public import ReasLib.Optimization.Algorithms.BlockCoordinateDescent.PALMOmegaLimit
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Instances.EReal.Lemmas
import ReasLib.Analysis.KurdykaLojasiewicz.Desingularizer
import ReasLib.Analysis.KurdykaLojasiewicz.LocalConvergence
import ReasLib.Analysis.Series.SummationByParts
import ReasLib.Optimization.Problems.TwoBlockObjective

/-!
# Finite length and convergence of PALM

For a bounded two-block PALM run whose objective satisfies the
Kurdyka–Łojasiewicz property, the sufficient-decrease and
subgradient bounds yield summability of the step lengths in the
Euclidean product norm. The finite-length estimate makes the iterates
Cauchy, and the limit belongs to the critical set defined by the
limiting subdifferential.
-/

public section

open Filter Set
open scoped NNReal Topology

namespace PALM

variable {n m : ℕ}
  {f : EuclideanSpace ℝ (Fin n) → WithTop ℝ} {g : EuclideanSpace ℝ (Fin m) → WithTop ℝ}
  {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
  {L₁ : EuclideanSpace ℝ (Fin m) → NNReal} {L₂ : EuclideanSpace ℝ (Fin n) → NNReal}
  {γ₁ γ₂ : ℝ} {s₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
  {z : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
  (hfProper : WithTop.IsProper f) (hfLsc : LowerSemicontinuous f)
  (hgProper : WithTop.IsProper g) (hgLsc : LowerSemicontinuous g) (hH : ContDiff ℝ 1 H)
  (hObjectiveBelow : BddBelow (Set.range (objective f g H)))
  (hfBelow : BddBelow (Set.range f)) (hgBelow : BddBelow (Set.range g))
  (hSliceX : ReasLib.SliceHasLipschitzGradient (fun y x ↦ H (x, y)) L₁)
  (hSliceY : ReasLib.SliceHasLipschitzGradient (fun x y ↦ H (x, y)) L₂)
  (hModuliX : NNReal.HasPositiveIntervalBounds (fun k ↦ L₁ (z k).2))
  (hModuliY : NNReal.HasPositiveIntervalBounds (fun k ↦ L₂ (z k).1))
  (hJoint : ReasLib.HasLipschitzGradientOnBounded
    (fun s : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦ H s.ofLp))
  (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂)
  (hRun : IsRun f g H L₁ L₂ γ₁ γ₂ s₀ z) (hBounded : Bornology.IsBounded (Set.range z))
  (hKL : KurdykaLojasiewicz.IsKL
    (fun s : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦
      objective f g H s.ofLp))

include hfProper hfLsc hgProper hgLsc hH hObjectiveBelow hfBelow hgBelow hSliceX hSliceY
  hModuliX hModuliY hJoint hγ₁ hγ₂ hRun hBounded hKL

set_option maxHeartbeats 800000 in
/-- The ℓ² step norms of a bounded PALM run for a KL objective are summable,
starting with the step from `z 1` to `z 2`. -/
theorem summable_step_norm :
    Summable (fun j : ℕ ↦ ‖WithLp.toLp 2 (z (j + 2) - z (j + 1))‖) := by
  classical
  let w k := WithLp.toLp 2 (z k)
  let d k := ‖WithLp.toLp 2 (z (k + 1) - z k)‖
  let σ := objective f g H ∘ @WithLp.ofLp 2 _
  let F : _ → EReal := WithBot.some ∘ σ
  let e j := (F (w (j + 1))).toReal
  let Ω := omegaLimit atTop (fun k (_ : Unit) ↦ z k) {()}
  let K := WithLp.toLp 2 '' Ω
  have hEval p : F (WithLp.toLp 2 p) = (WithBot.some (objective f g H p) : EReal) :=
    PALM.lifted_objective_apply p
  -- Recover the common real energy level and the uniform sufficient decrease.
  obtain ⟨x, hx⟩ : Ω.Nonempty := PALM.omegaLimit_nonempty hfProper hfLsc hgProper hgLsc hH
    hObjectiveBelow hfBelow hgBelow hSliceX hSliceY hModuliX hModuliY hJoint hγ₁ hγ₂ hRun hBounded
  have hFinite := PALM.objective_finite_on_omegaLimit hfProper hfLsc hgProper hgLsc hH
    hObjectiveBelow hfBelow hgBelow hSliceX hSliceY hModuliX hModuliY hJoint hγ₁ hγ₂ hRun hBounded
  let c := (F (WithLp.toLp 2 x)).toReal
  have hLimit : Tendsto e atTop (𝓝 c) := by
    simpa only [e, w, c, hEval] using
      PALM.tendsto_real_energy_at_omegaLimit hfProper hfLsc hgProper hgLsc hH hObjectiveBelow hfBelow
        hgBelow hSliceX hSliceY hModuliX hModuliY hJoint hγ₁ hγ₂ hRun hx (hFinite x hx)
  have hIntervals := And.intro hModuliX hModuliY
  obtain ⟨⟨loX, _, hLoX, hX⟩, ⟨loY, _, hLoY, hY⟩⟩ := hIntervals
  let a := min ((γ₁ - 1) * (loX : ℝ)) ((γ₂ - 1) * (loY : ℝ)) / 2
  have ha : 0 < a := half_pos (lt_min (mul_pos (sub_pos.mpr hγ₁) (NNReal.coe_pos.mpr hLoX))
    (mul_pos (sub_pos.mpr hγ₂) (NNReal.coe_pos.mpr hLoY)))
  have hBot j : F (w (j + 1)) ≠ ⊥ := WithBot.coe_ne_bot
  have hTop j : F (w (j + 1)) < ⊤ := by
    simp only [w, hEval]
    exact WithBot.coe_lt_coe.mpr (objective_lt_top_succ hfProper hgProper hRun j)
  have hEnergy j : (e j : WithTop ℝ) = objective f g H (z (j + 1)) := by
    apply WithBot.coe_inj.mp
    exact (EReal.coe_toReal (hTop j).ne (hBot j)).trans (hEval (z (j + 1)))
  have hDrop j : a * d (j + 1) ^ 2 ≤ e j - e (j + 1) := by
    apply le_sub_iff_add_le.mpr
    apply WithTop.coe_le_coe.mp
    rw [WithTop.coe_add, hEnergy (j + 1), hEnergy j]
    exact sufficientDecrease hfProper hfLsc hgProper hgLsc hH hObjectiveBelow hfBelow hgBelow
      hSliceX hSliceY hLoX hLoY hX hY hJoint hγ₁ hγ₂ hRun (j + 1)
  have hd j : 0 ≤ d j := norm_nonneg _
  have hAnti : Antitone e := antitone_nat_of_succ_le fun j ↦
    sub_nonneg.mp ((mul_nonneg ha.le (sq_nonneg _)).trans (hDrop j))
  have hLower j : c ≤ e j :=
    le_of_tendsto hLimit ((eventually_ge_atTop j).mono fun _ hj ↦ hAnti hj)
  -- Attainment exhausts the energy drop, so the remaining lengths vanish without KL.
  by_cases hHit : ∃ N, e N = c
  · exact KurdykaLojasiewicz.summable_of_attained_energy ha hAnti hLower hHit hDrop
  -- Uniformize KL on the lifted cluster set, using criticality at its finite level.
  have hKNonempty : K.Nonempty := ⟨WithLp.toLp 2 x, mem_image_of_mem _ hx⟩
  have hKCompact : IsCompact K := (PALM.omegaLimit_compact hfProper hfLsc hgProper hgLsc hH
    hObjectiveBelow hfBelow hgBelow hSliceX hSliceY hModuliX hModuliY
    hJoint hγ₁ hγ₂ hRun hBounded).image (WithLp.prod_continuous_toLp 2 _ _)
  have hConst := PALM.objective_constant_on_omegaLimit hfProper hfLsc hgProper hgLsc hH
    hObjectiveBelow hfBelow hgBelow hSliceX hSliceY hModuliX hModuliY
    hJoint hγ₁ hγ₂ hRun hBounded
  have hCritical : K ⊆ Subdifferential.criticalSet F :=
    PALM.omegaLimit_subset_critical hfProper hfLsc hgProper hgLsc hH hObjectiveBelow hfBelow hgBelow
      hSliceX hSliceY hModuliX hModuliY hJoint hγ₁ hγ₂ hRun hBounded
  have hLevel : ∀ y ∈ K, F y = (c : EReal) := by
    rintro _ ⟨y, hy, rfl⟩
    simp only [c, hEval, hConst y hy x hx]
    exact (EReal.coe_toReal (WithBot.coe_lt_coe.mpr (hFinite x hx)).ne WithBot.coe_ne_bot).symm
  have hPointKL : ∀ y ∈ K, ∃ φ, KurdykaLojasiewicz.AtWith F y φ := by
    intro y hy
    apply KurdykaLojasiewicz.at_iff_exists.mp (hKL y ?_)
    refine ⟨0, Subdifferential.mem_limitingOnDomain_iff.mpr ⟨?_, hCritical hy⟩⟩
    obtain ⟨p, hp, rfl⟩ := hy
    simpa only [WithLp.ofLp_toLp] using hFinite p hp
  obtain ⟨ε, r, φ, hε, hr, hφ, hUniform⟩ :=
    KurdykaLojasiewicz.uniformizeAtFiniteLevel hKCompact hKNonempty hLevel hPointKL
  -- The positive energy gap and the distance to the cluster set both enter the KL window.
  let s j := e j - c
  have hGap j : 0 < s j := sub_pos.mpr (lt_of_le_of_ne (hLower j) fun h ↦ hHit ⟨j, h.symm⟩)
  have hGapLimit : Tendsto s atTop (𝓝 0) := by
    simpa only [sub_self, s] using hLimit.sub_const c
  have hGapWindow : ∀ᶠ j in atTop, s j ∈ Ioo 0 r :=
    (hGapLimit.eventually_lt_const hr).mono fun j hj ↦ ⟨hGap j, hj⟩
  have hDist : Tendsto (fun j ↦ Metric.infDist (w (j + 1)) K) atTop (𝓝 0) :=
    (PALM.tendsto_infDist_omegaLimit hfProper hfLsc hgProper hgLsc hH hObjectiveBelow
      hfBelow hgBelow hSliceX hSliceY hModuliX hModuliY
      hJoint hγ₁ hγ₂ hRun hBounded).comp (tendsto_add_atTop_nat 1)
  have hTube : ∀ᶠ j in atTop, Metric.infEDist (w (j + 1)) K < ENNReal.ofReal ε := by
    refine (hDist.eventually_lt_const hε).mono fun j hj ↦ ?_
    have hOfReal := (ENNReal.ofReal_lt_ofReal_iff hε).mpr hj
    simpa only [Metric.infDist,
      ENNReal.ofReal_toReal (Metric.infEDist_ne_top hKNonempty)] using hOfReal
  -- The residual of step `j` controls the derivative at the energy of `z (j+1)`.
  obtain ⟨b, hb, hResidual⟩ := PALM.exists_limiting_subgradient_norm_bound hfProper hfLsc hgProper hgLsc hH
    hObjectiveBelow hfBelow hgBelow hSliceX hSliceY hModuliX hModuliY hJoint hγ₁ hγ₂ hRun hBounded
  let P j := φ (s j)
  obtain ⟨_, hNonneg, _, _, _, hDerivPos⟩ := KurdykaLojasiewicz.isDesingularizingOn_coe_iff.mp hφ
  have hPotential : ∀ᶠ j in atTop, 0 ≤ P j :=
    hGapWindow.mono fun _ hj ↦ hNonneg _ ⟨hj.1.le, hj.2⟩
  refine Real.summable_of_eventually_two_mul_le_add_sub hd (div_nonneg hb ha.le) hPotential ?_
  filter_upwards [hGapWindow, hTube] with j hj htube
  obtain ⟨_, hMem, hNorm⟩ := hResidual j
  have hDeriv := (hDerivPos _ hj).le
  have hRealKL := KurdykaLojasiewicz.one_le_mul_of_kl_of_mem hMem hNorm hDeriv (hUniform _ (hBot j) (hTop j) htube hj)
  -- The next step spends the energy drop, which concavity transfers to `P`.
  have hDescent : a * d (j + 1) ^ 2 ≤ s j - s (j + 1) := by
    simpa only [s, sub_sub_sub_cancel_right] using hDrop j
  have hTangent := KurdykaLojasiewicz.IsDesingularizingOn.deriv_mul_sub_le_drop hφ hj (hGap _).le
    (sub_le_sub_right (hAnti (Nat.le_succ j)) c)
  exact KurdykaLojasiewicz.two_step_length_of_kl ha (hd j) hb hRealKL
    ((mul_le_mul_of_nonneg_left hDescent hDeriv).trans hTangent)

/-- A bounded PALM run for a KL objective converges to a point in the
limiting critical set of that objective, viewed on the ℓ² product. -/
theorem tendsto_critical :
    ∃ limit, Filter.Tendsto z Filter.atTop (𝓝 limit) ∧
      WithLp.toLp 2 limit ∈
        Subdifferential.criticalSet (WithBot.some ∘ objective f g H ∘ WithLp.ofLp) := by
  -- The finite-length tail is Cauchy in the complete ℓ² product.
  let w j := WithLp.toLp 2 (z (j + 1))
  have hDist j : dist (w j) (w j.succ) = ‖WithLp.toLp 2 (z (j + 2) - z (j + 1))‖ := by
    rw [dist_comm, dist_eq_norm, WithLp.toLp_sub]
  have hLength := PALM.summable_step_norm hfProper hfLsc hgProper hgLsc hH hObjectiveBelow hfBelow
    hgBelow hSliceX hSliceY hModuliX hModuliY hJoint hγ₁ hγ₂ hRun hBounded hKL
  have hDistanceLength : Summable (fun j ↦ dist (w j) (w j.succ)) := by
    simpa only [hDist] using hLength
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hDistanceLength)
  -- Forget the lift and remove the shift; the resulting limit is in the cluster set.
  have hTendsto : Tendsto z atTop (𝓝 p.ofLp) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    simpa only [Function.comp_def, w, WithLp.ofLp_toLp] using
      ((WithLp.prod_continuous_ofLp 2 _ _).tendsto p).comp hp
  refine ⟨p.ofLp, hTendsto, ?_⟩
  have hCluster : p.ofLp ∈ omegaLimit atTop (fun k (_ : Unit) ↦ z k) {()} :=
    (mem_omegaLimit_singleton_iff_mapClusterPt _ _ () _).mpr hTendsto.mapClusterPt
  exact PALM.omegaLimit_subset_critical hfProper hfLsc hgProper hgLsc hH hObjectiveBelow hfBelow
    hgBelow hSliceX hSliceY hModuliX hModuliY hJoint hγ₁ hγ₂ hRun hBounded
    (mem_image_of_mem _ hCluster)

end PALM
