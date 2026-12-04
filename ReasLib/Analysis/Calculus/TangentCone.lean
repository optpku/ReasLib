/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Calculus.TangentCone.Seq
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sequential descriptions of the positive tangent cone

A direction belongs to the positive tangent cone when it is the limit of
directions that give feasible increments with positive step sizes tending
to zero. On the unit sphere, the same cone is characterized by limits of
normalized secants to distinct feasible points approaching the base point.

For a real-valued function, `levelSetTangentDirections` specializes the
unit-direction construction to the equality level set through the base
point.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Section 8.2.
-/

open Filter
open scoped Pointwise Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A nonzero positive tangent direction admits a feasible increment of arbitrarily small norm
whose rescaling by a nonnegative scalar above any prescribed bound approximates the direction. -/
private lemma exists_scaled_feasible_step_near
    {X : Set E} {xStar d : E} (hd : d ∈ posTangentConeAt X xStar) (hd0 : d ≠ 0)
    {ε : ℝ} (hε : 0 < ε) (R : NNReal) :
    ∃ c : NNReal, ∃ e : E,
      R < c ∧ xStar + e ∈ X ∧ ‖e‖ < ε ∧ ‖(c : ℝ) • e - d‖ < ε := by
  let η : ℝ := min ε (‖d‖ / (2 * ((R : ℝ) + 1)))
  have hη_pos : 0 < η := by
    refine lt_min hε ?_
    have hd_norm : 0 < ‖d‖ := norm_pos_iff.mpr hd0
    positivity
  rw [posTangentConeAt, tangentConeAt_def, Set.mem_ofPred, clusterPt_iff_nonempty] at hd
  let feasibleSteps : Set E := (xStar + ·) ⁻¹' X ∩ Metric.ball (0 : E) η
  let scaledSteps : Set E := (Set.univ : Set NNReal) • feasibleSteps
  have hscaled :
      scaledSteps ∈ ((⊤ : Filter NNReal) • nhdsWithin (0 : E) ((xStar + ·) ⁻¹' X)) := by
    refine Filter.mem_smul.2 ?_
    refine ⟨Set.univ, by simp, feasibleSteps, ?_, ?_⟩
    · dsimp [feasibleSteps]
      exact inter_mem_nhdsWithin ((xStar + ·) ⁻¹' X) (Metric.ball_mem_nhds (0 : E) hη_pos)
    · intro y hy
      simpa [scaledSteps] using hy
  have hnonempty : (Metric.ball d η ∩ scaledSteps).Nonempty := by
    exact hd (U := Metric.ball d η) (Metric.ball_mem_nhds d hη_pos) (V := scaledSteps) hscaled
  rcases hnonempty with ⟨y, hy, hscaledY⟩
  rcases hscaledY with ⟨c, -, e, he, rfl⟩
  rcases he with ⟨hfeasible, heBall⟩
  have he_small_η : ‖e‖ < η := by
    simpa [Metric.mem_ball, dist_eq_norm] using heBall
  have hclose_η : ‖(c : ℝ) • e - d‖ < η := by
    simpa [Metric.mem_ball, dist_eq_norm, NNReal.smul_def] using hy
  have hc_gt : R < c := by
    by_contra hCR
    have hc_le : c ≤ R := le_of_not_gt hCR
    have htriangle : ‖d‖ ≤ ‖(c : ℝ) • e - d‖ + ‖(c : ℝ) • e‖ := by
      calc
        ‖d‖ = ‖(d - (c : ℝ) • e) + (c : ℝ) • e‖ := by
          simp [sub_eq_add_neg, add_assoc]
        _ ≤ ‖d - (c : ℝ) • e‖ + ‖(c : ℝ) • e‖ := norm_add_le _ _
        _ = ‖(c : ℝ) • e - d‖ + ‖(c : ℝ) • e‖ := by rw [norm_sub_rev]
    have hscale_le : ‖(c : ℝ) • e‖ ≤ (R : ℝ) * η := by
      rw [norm_smul]
      have hc_le' : ‖(c : ℝ)‖ ≤ (R : ℝ) := by
        simpa [Real.norm_of_nonneg c.2] using (show (c : ℝ) ≤ R by exact_mod_cast hc_le)
      exact le_trans
        (mul_le_mul_of_nonneg_right hc_le' (norm_nonneg _))
        (mul_le_mul_of_nonneg_left he_small_η.le (by positivity))
    have hsum_lt : ‖(c : ℝ) • e - d‖ + ‖(c : ℝ) • e‖ < η + (R : ℝ) * η :=
      add_lt_add_of_lt_of_le hclose_η hscale_le
    have hη_bound : η ≤ ‖d‖ / (2 * ((R : ℝ) + 1)) := min_le_right _ _
    have hbound' : ((R : ℝ) + 1) * η ≤ ‖d‖ / 2 := by
      have hmul :=
        mul_le_mul_of_nonneg_left hη_bound (show 0 ≤ (R : ℝ) + 1 by positivity)
      have hR1 : (0 : ℝ) < (R : ℝ) + 1 := by positivity
      calc
        ((R : ℝ) + 1) * η
            ≤ ((R : ℝ) + 1) * (‖d‖ / (2 * ((R : ℝ) + 1))) := hmul
        _ = ‖d‖ / 2 := by
            field_simp [hR1.ne']
    have hbound : η + (R : ℝ) * η ≤ ‖d‖ / 2 := by
      simpa [add_mul, one_mul, add_comm, add_left_comm, add_assoc] using hbound'
    have hd_norm : 0 < ‖d‖ := norm_pos_iff.mpr hd0
    have hhalf_lt : ‖d‖ / 2 < ‖d‖ := by nlinarith
    have hsum_lt_d : ‖(c : ℝ) • e - d‖ + ‖(c : ℝ) • e‖ < ‖d‖ := by
      exact lt_of_lt_of_le hsum_lt (le_of_lt (lt_of_le_of_lt hbound hhalf_lt))
    exact (lt_irrefl ‖d‖) (lt_of_le_of_lt htriangle hsum_lt_d)
  refine ⟨c, e, hc_gt, hfeasible, ?_, ?_⟩
  · exact lt_of_lt_of_le he_small_η (min_le_left _ _)
  · exact lt_of_lt_of_le hclose_η (min_le_left _ _)

/-- If each nonnegative scalar `c k` is strictly greater than `k + 1`, its real reciprocal
tends to zero. -/
private lemma tendsto_reciprocal_of_linear_lower_bound {c : ℕ → NNReal}
    (hc : ∀ k, (((k + 1 : ℕ) : NNReal)) < c k) :
    Tendsto (fun k ↦ ((c k : ℝ))⁻¹) atTop (nhds (0 : ℝ)) := by
  refine squeeze_zero (fun k ↦ by positivity) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
  intro k
  have hk_pos : (0 : ℝ) < k + 1 := by positivity
  have hck : (k + 1 : ℝ) ≤ c k := by
    exact_mod_cast (hc k).le
  simpa [one_div] using one_div_le_one_div_of_le hk_pos hck

/-- Feasible directions converging to `d` with strictly positive step sizes tending to zero
witness that `d` lies in the positive tangent cone. -/
private lemma mem_posTangentConeAt_of_exists_seq_pos
    {X : Set E} {xStar d : E}
    (h :
      ∃ dSeq : ℕ → E, ∃ delta : ℕ → ℝ,
        (∀ k, 0 < delta k) ∧
        (∀ k, xStar + delta k • dSeq k ∈ X) ∧
        Tendsto dSeq atTop (nhds d) ∧
        Tendsto delta atTop (nhds (0 : ℝ))) :
    d ∈ posTangentConeAt X xStar := by
  rcases h with ⟨dSeq, delta, hdelta_pos, hmem, hdSeq, hdelta⟩
  let c : ℕ → NNReal := fun k ↦ ⟨(delta k)⁻¹, inv_nonneg.mpr (le_of_lt (hdelta_pos k))⟩
  have hstep_zero : Tendsto (fun k ↦ delta k • dSeq k) atTop (nhds (0 : E)) := by
    -- The feasible increments vanish because scalar multiplication is continuous at `(0, d)`.
    simpa using hdelta.smul hdSeq
  have hscaled :
      Tendsto (fun k ↦ c k • (delta k • dSeq k)) atTop (nhds d) := by
    -- Rescaling by the reciprocal positive scalar recovers the original sequence `dSeq`.
    have hEq : (fun k ↦ c k • (delta k • dSeq k)) = dSeq := by
      funext k
      have hk : delta k ≠ 0 := ne_of_gt (hdelta_pos k)
      rw [NNReal.smul_def, smul_smul]
      change ((((delta k)⁻¹ : ℝ) * delta k) • dSeq k) = dSeq k
      simp [hk]
    simpa [hEq] using hdSeq
  rw [posTangentConeAt]
  exact mem_tangentConeAt_of_seq atTop c (fun k ↦ delta k • dSeq k) hstep_zero
    (Filter.Eventually.of_forall hmem) hscaled

/-- If zero lies in the positive tangent cone at `xStar`, closure supplies feasible directions
converging to zero with strictly positive step sizes tending to zero. -/
private lemma exists_seq_pos_of_mem_posTangentConeAt_zero
    {X : Set E} {xStar : E} (hd : (0 : E) ∈ posTangentConeAt X xStar) :
    ∃ dSeq : ℕ → E, ∃ delta : ℕ → ℝ,
      (∀ k, 0 < delta k) ∧
      (∀ k, xStar + delta k • dSeq k ∈ X) ∧
      Tendsto dSeq atTop (nhds (0 : E)) ∧
      Tendsto delta atTop (nhds (0 : ℝ)) := by
  have hx_closure : xStar ∈ closure X := by
    rw [posTangentConeAt] at hd
    exact mem_closure_of_nonempty_tangentConeAt ⟨0, hd⟩
  rw [Metric.mem_closure_iff] at hx_closure
  have hchoose :
      ∀ k : ℕ,
        ∃ e : E, xStar + e ∈ X ∧ ‖e‖ < (((k + 1 : ℝ))⁻¹)^2 := by
    intro k
    rcases hx_closure ((((k + 1 : ℝ))⁻¹)^2) (by positivity) with ⟨y, hyX, hyBall⟩
    refine ⟨y - xStar, ?_, ?_⟩
    · simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hyX
    · simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hyBall
  choose e hmem he_small using hchoose
  refine ⟨fun k ↦ (k + 1 : ℝ) • e k, fun k ↦ ((k + 1 : ℝ))⁻¹, ?_, ?_, ?_, ?_⟩
  · intro k
    positivity
  · intro k
    have hk : (k + 1 : ℝ) ≠ 0 := by positivity
    simpa [smul_smul, hk] using hmem k
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun k ↦ norm_nonneg _) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    intro k
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hmul :
        (k + 1 : ℝ) * ‖e k‖ ≤ (k + 1 : ℝ) * (((k + 1 : ℝ))⁻¹)^2 := by
      exact mul_le_mul_of_nonneg_left (he_small k).le (by positivity)
    have hk : (0 : ℝ) < k + 1 := by positivity
    calc
      (k + 1 : ℝ) * ‖e k‖ ≤ (k + 1 : ℝ) * (((k + 1 : ℝ))⁻¹)^2 := hmul
      _ = ((k + 1 : ℝ))⁻¹ := by
          field_simp [hk.ne']
      _ = 1 / ((k + 1 : ℝ)) := by rw [one_div]
  · simpa [one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (nhds (0 : ℝ)))

/-- A positive tangent direction is the limit of feasible directions with strictly positive
step sizes tending to zero. -/
private lemma exists_seq_pos_of_mem_posTangentConeAt
    {X : Set E} {xStar d : E} (hd : d ∈ posTangentConeAt X xStar) :
    ∃ dSeq : ℕ → E, ∃ delta : ℕ → ℝ,
      (∀ k, 0 < delta k) ∧
      (∀ k, xStar + delta k • dSeq k ∈ X) ∧
      Tendsto dSeq atTop (nhds d) ∧
      Tendsto delta atTop (nhds (0 : ℝ)) := by
  rcases eq_or_ne d 0 with rfl | hd0
  · exact exists_seq_pos_of_mem_posTangentConeAt_zero hd
  have hchoose :
      ∀ k : ℕ,
        ∃ c : NNReal, ∃ e : E,
          (((k + 1 : ℕ) : NNReal)) < c ∧
          xStar + e ∈ X ∧
          ‖e‖ < ((k + 1 : ℝ))⁻¹ ∧
          ‖(c : ℝ) • e - d‖ < ((k + 1 : ℝ))⁻¹ := by
    intro k
    exact exists_scaled_feasible_step_near
      (d := d) hd hd0 (ε := ((k + 1 : ℝ))⁻¹) (by positivity) (((k + 1 : ℕ) : NNReal))
  choose c e hc hmem he_small hclose using hchoose
  refine ⟨fun k ↦ (c k : ℝ) • e k, fun k ↦ ((c k : ℝ))⁻¹, ?_, ?_, ?_, ?_⟩
  · intro k
    have hc_pos : (0 : ℝ) < c k := by
      exact lt_trans (by positivity) (show (k + 1 : ℝ) < c k by exact_mod_cast hc k)
    positivity
  · intro k
    -- The reciprocal step size exactly cancels the positive rescaling `c k`.
    have hc_ne : (c k : ℝ) ≠ 0 := by
      have hc_pos : (0 : ℝ) < c k := by
        exact lt_trans (by positivity) (show (k + 1 : ℝ) < c k by exact_mod_cast hc k)
      exact ne_of_gt hc_pos
    simpa [smul_smul, hc_ne] using hmem k
  · -- The rescaled directions approach `d` with the prescribed `1 / (k + 1)` error.
    apply tendsto_iff_norm_sub_tendsto_zero.2
    refine squeeze_zero (fun k ↦ norm_nonneg _) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    intro k
    simpa using (hclose k).le
  · -- The reciprocal positive step sizes go to zero because `c k ≥ k + 1`.
    exact tendsto_reciprocal_of_linear_lower_bound hc

/-- A vector `d` belongs to the canonical
positive tangent cone `posTangentConeAt X xStar` exactly when there exist sequences `dSeq` and
positive step sizes `delta` such that `xStar + delta k • dSeq k ∈ X` for all `k`, `dSeq ⟶ d`,
and `delta ⟶ 0`. -/
public theorem mem_posTangentConeAt_iff_exists_seq_pos
    {X : Set E} {xStar d : E} :
    d ∈ posTangentConeAt X xStar ↔
      ∃ dSeq : ℕ → E, ∃ delta : ℕ → ℝ,
        (∀ k, 0 < delta k) ∧
        (∀ k, xStar + delta k • dSeq k ∈ X) ∧
        Tendsto dSeq atTop (nhds d) ∧
        Tendsto delta atTop (nhds (0 : ℝ)) := by
  constructor
  · -- The cluster-point characterization gives
    -- arbitrarily small feasible increments with arbitrarily large positive rescaling.
    exact exists_seq_pos_of_mem_posTangentConeAt
  · -- The converse is the canonical sequential criterion for tangent-cone membership.
    exact mem_posTangentConeAt_of_exists_seq_pos


/-- A vector is a unit direction in the positive tangent cone to `X` at `x` exactly when it
is a limit of normalized secants from `x` to points of `X` distinct from `x` and tending to
`x`. -/
public theorem mem_posTangentConeAt_inter_unitSphere_iff_exists_secants
    {X : Set E} {x s : E} :
    s ∈ posTangentConeAt X x ∩ Metric.sphere (0 : E) 1 ↔
      ∃ y : ℕ → E,
        Tendsto y atTop (𝓝 x) ∧
        (∀ k : ℕ, y k ≠ x) ∧
        (∀ k : ℕ, y k ∈ X) ∧
        Tendsto (fun k ↦ ‖y k - x‖⁻¹ • (y k - x)) atTop (𝓝 s) := by
  simp only [Set.mem_inter_iff, mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨hs, hnorm⟩
    have hs_ne : s ≠ 0 := norm_ne_zero_iff.mp (hnorm.symm ▸ one_ne_zero)
    rcases mem_tangentConeAt_iff_exists_seq.mp hs with ⟨c, d, hd₀, hlevel, hcd⟩
    have hcd_ne : ∀ᶠ n in atTop, c n • d n ≠ 0 := hcd.eventually_ne hs_ne
    obtain ⟨N, hN⟩ :
        ∃ N, ∀ n : ℕ,
          x + d (n + N) ∈ X ∧ c (n + N) • d (n + N) ≠ 0 := by
      obtain ⟨N, hN⟩ := (hlevel.and hcd_ne).exists_forall_of_atTop
      exact ⟨N, fun n ↦ hN (n + N) (Nat.le_add_left N n)⟩
    refine ⟨fun n ↦ x + d (n + N), ?_, ?_, ?_, ?_⟩
    · have hd₀' : Tendsto (fun n ↦ d (n + N)) atTop (𝓝 (0 : E)) := by
        exact hd₀.comp (tendsto_add_atTop_nat N)
      simpa using tendsto_const_nhds.add hd₀'
    · intro n hEq
      have hd_ne : d (n + N) ≠ 0 := right_ne_zero_of_smul (hN n).2
      exact hd_ne (by simpa using congrArg (fun z ↦ z - x) hEq)
    · exact fun n ↦ (hN n).1
    · have hcd' : Tendsto (fun n ↦ c (n + N) • d (n + N)) atTop (𝓝 s) := by
        exact hcd.comp (tendsto_add_atTop_nat N)
      have hnormalize :
          ContinuousAt (fun z : E ↦ ‖z‖⁻¹ • z) s :=
        (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hs_ne)).smul continuousAt_id
      have hnormalized :
          Tendsto (fun n ↦ ‖c (n + N) • d (n + N)‖⁻¹ • (c (n + N) • d (n + N))) atTop (𝓝 s) := by
        have hs_normalized : ‖s‖⁻¹ • s = s := by simp [hnorm]
        rw [← hs_normalized]
        exact hnormalize.tendsto.comp hcd'
      have hnormalized_eq :
          (fun n ↦ ‖c (n + N) • d (n + N)‖⁻¹ • (c (n + N) • d (n + N))) =ᶠ[atTop]
            fun n ↦ ‖d (n + N)‖⁻¹ • d (n + N) := by
        exact Eventually.of_forall fun n ↦ by
          set cn : NNReal := c (n + N)
          set dn : E := d (n + N)
          have hprod_ne : cn • dn ≠ 0 := by
            exact (hN n).2
          have hc_ne : (cn : ℝ) ≠ 0 := by
            intro hc
            have hc0 : cn = 0 := NNReal.coe_eq_zero.mp hc
            exact hprod_ne (by simp [hc0])
          have hd_ne : dn ≠ 0 := right_ne_zero_of_smul hprod_ne
          have hnorm_d_ne : ‖dn‖ ≠ 0 := norm_ne_zero_iff.mpr hd_ne
          have hnorm_cn : ‖(cn : ℝ)‖ = (cn : ℝ) := by
            rw [Real.norm_eq_abs]
            exact abs_of_nonneg cn.2
          change ‖(cn : ℝ) • dn‖⁻¹ • ((cn : ℝ) • dn) = ‖dn‖⁻¹ • dn
          rw [norm_smul, smul_smul, hnorm_cn]
          congr 1
          field_simp [hc_ne, hnorm_d_ne, mul_comm, mul_left_comm, mul_assoc]
      have hsecant :
          Tendsto (fun n ↦ ‖d (n + N)‖⁻¹ • d (n + N)) atTop (𝓝 s) :=
        Tendsto.congr' hnormalized_eq hnormalized
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hsecant
  · rintro ⟨y, hy, hy_ne, hy_level, hy_secant⟩
    refine ⟨?_, ?_⟩
    · change s ∈ tangentConeAt NNReal X x
      have hy_sub : Tendsto (fun k ↦ y k - x) atTop (𝓝 (0 : E)) := by
        have hy_const : Tendsto (fun _ : ℕ ↦ x) atTop (𝓝 x) := tendsto_const_nhds
        simpa using hy.sub hy_const
      have hy_level' : ∀ᶠ k in atTop, x + (y k - x) ∈ X :=
        .of_forall fun k ↦ by
          simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hy_level k
      have hy_secant' :
          Tendsto
            (fun k ↦ (Real.toNNReal ‖y k - x‖⁻¹ : NNReal) • (y k - x))
            atTop (𝓝 s) := by
        refine Tendsto.congr' ?_ hy_secant
        exact .of_forall fun k ↦ by
          change ‖y k - x‖⁻¹ • (y k - x) =
            ((Real.toNNReal ‖y k - x‖⁻¹ : ℝ) • (y k - x))
          have hnonneg : 0 ≤ ‖y k - x‖⁻¹ := by positivity
          simp [Real.toNNReal_of_nonneg hnonneg]
      exact mem_tangentConeAt_of_seq atTop
        (fun k ↦ (Real.toNNReal ‖y k - x‖⁻¹ : NNReal))
        (fun k ↦ y k - x) hy_sub hy_level' hy_secant'
    · have hnorm_t :
          Tendsto (fun k ↦ ‖‖y k - x‖⁻¹ • (y k - x)‖) atTop (𝓝 ‖s‖) :=
        Tendsto.comp continuous_norm.continuousAt hy_secant
      have hnorm_eq :
          (fun k ↦ ‖‖y k - x‖⁻¹ • (y k - x)‖) =ᶠ[atTop] fun _ : ℕ ↦ (1 : ℝ) :=
        .of_forall fun k ↦ by
          have hnorm_ne : ‖y k - x‖ ≠ 0 := by
            exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hy_ne k))
          simp [norm_smul, hnorm_ne]
      exact tendsto_nhds_unique (Tendsto.congr' hnorm_eq hnorm_t) tendsto_const_nhds

/-- The directions tangent to the level set of `f` through `xbar` are the unit vectors in
the positive tangent cone to the equality fiber `f ⁻¹' {f xbar}` at `xbar`. -/
@[expose] public def levelSetTangentDirections (f : E → ℝ) (xbar : E) : Set E :=
  posTangentConeAt (f ⁻¹' {f xbar}) xbar ∩ Metric.sphere (0 : E) 1

/-- A level-set tangent direction belongs to the positive tangent cone to the equality fiber
through `xbar` and has unit norm. -/
@[simp] public theorem mem_levelSetTangentDirections_iff {f : E → ℝ} {xbar s : E} :
    s ∈ levelSetTangentDirections f xbar ↔
      s ∈ posTangentConeAt (f ⁻¹' {f xbar}) xbar ∧ ‖s‖ = 1 := by
  simp [levelSetTangentDirections]

/-- A vector is tangent to the level set of `f` through `xbar` exactly when it is a limit of
normalized secants to points on that level set distinct from `xbar` and tending to `xbar`. -/
public theorem mem_levelSetTangentDirections_iff_exists_secants
    {f : E → ℝ} {xbar s : E} :
    s ∈ levelSetTangentDirections f xbar ↔
      ∃ y : ℕ → E,
        Tendsto y atTop (𝓝 xbar) ∧
        (∀ k : ℕ, y k ≠ xbar) ∧
        (∀ k : ℕ, y k ∈ f ⁻¹' {f xbar}) ∧
        Tendsto (fun k ↦ ‖y k - xbar‖⁻¹ • (y k - xbar)) atTop (𝓝 s) :=
  mem_posTangentConeAt_inter_unitSphere_iff_exists_secants
