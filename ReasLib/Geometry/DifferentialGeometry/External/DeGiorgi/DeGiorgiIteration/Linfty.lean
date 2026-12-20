/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
Upstream project: https://github.com/scottnarmstrong/DeGiorgi
-/

-- Modified 2026-04-28: updated internal import paths for project namespace
-- Modified 2026-05-16: style-warning cleanup
-- Modified 2026-08-20: made the pre-iteration energy coefficient nonnegative explicitly
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.DeGiorgiIteration.Recurrence
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.Localization
import ReasLib.Analysis.Calculus.RadialCutoff

/-!
# De Giorgi Iteration: Linfty Assembly

This module contains the final De Giorgi iteration assembly, from the
canonical energy sequence to the Linfty endpoint theorems.
-/

noncomputable section

open MeasureTheory Metric Filter
open scoped NNReal

namespace DeGiorgi

section LinftyAssembly

variable {d : ℕ} [NeZero d]

local notation "E" => AmbientSpace d

/-- Canonical De Giorgi energy sequence on nested balls and levels. -/
noncomputable def deGiorgiEnergySeq
    (u : E → ℝ) (x₀ : E) (lamStar : ℝ) (n : ℕ) : ℝ :=
  ∫ x in Metric.ball x₀ (deGiorgiRadius n), |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2
    ∂volume

lemma deGiorgiTail_lt_one (n : ℕ) : deGiorgiTail n < 1 := by
  dsimp [deGiorgiTail]
  exact pow_lt_one₀ (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (by norm_num : (1 / 2 : ℝ) < 1) (Nat.succ_ne_zero n)

lemma deGiorgiRadius_gt_half (n : ℕ) : (1 / 2 : ℝ) < deGiorgiRadius n := by
  have htail_pos : 0 < deGiorgiTail n := deGiorgiTail_pos n
  dsimp [deGiorgiRadius]
  linarith

lemma deGiorgiRadius_lt_one (n : ℕ) : deGiorgiRadius n < 1 := by
  have htail_lt : deGiorgiTail n < 1 := deGiorgiTail_lt_one n
  dsimp [deGiorgiRadius]
  linarith

lemma deGiorgiLevel_lt {lamStar : ℝ} (hLamStar : 0 < lamStar) (n : ℕ) :
    deGiorgiLevel lamStar n < lamStar := by
  have htail_pos : 0 < deGiorgiTail n := deGiorgiTail_pos n
  have hone_sub_lt : 1 - deGiorgiTail n < 1 := sub_lt_self _ htail_pos
  have hmul_lt : lamStar * (1 - deGiorgiTail n) < lamStar * 1 := by
    exact mul_lt_mul_of_pos_left hone_sub_lt hLamStar
  simpa [deGiorgiLevel] using hmul_lt

omit [NeZero d] in
lemma positivePartSub_antitone
    {u : E → ℝ} {k₁ k₂ : ℝ} (hk : k₁ ≤ k₂) (x : E) :
    positivePartSub u k₂ x ≤ positivePartSub u k₁ x := by
  dsimp [positivePartSub]
  exact max_le_max (by linarith) le_rfl

omit [NeZero d] in
lemma positivePartSub_le_posPartZero
    {u : E → ℝ} {k : ℝ} (hk : 0 ≤ k) (x : E) :
    positivePartSub u k x ≤ max (u x) 0 := by
  simpa [positivePartSub] using positivePartSub_antitone (u := u) hk x

omit [NeZero d] in
lemma le_of_positivePartSub_eq_zero
    {u : E → ℝ} {k : ℝ} {x : E}
    (hzero : positivePartSub u k x = 0) :
    u x ≤ k := by
  by_cases hux : 0 ≤ u x - k
  · have hsub : u x - k = 0 := by
      simpa [positivePartSub, max_eq_left hux] using hzero
    linarith
  · linarith

omit [NeZero d] in
theorem ae_eq_zero_of_forall_setIntegral_sq_le_of_tendsto_zero
    {f : E → ℝ} {s : Set E} {Y : ℕ → ℝ}
    (hfi : IntegrableOn (fun x => |f x| ^ 2) s volume)
    (hbound : ∀ n, ∫ x in s, |f x| ^ 2 ∂volume ≤ Y n)
    (hY_tendsto : Tendsto Y atTop (nhds 0)) :
    ∀ᵐ x ∂(volume.restrict s), f x = 0 := by
  let I : ℝ := ∫ x in s, |f x| ^ 2 ∂volume
  have hI_nonneg : 0 ≤ I := by
    dsimp [I]
    refine integral_nonneg ?_
    intro x
    positivity
  have hI_zero : I = 0 := by
    by_contra hI_ne
    have hI_pos : 0 < I := lt_of_le_of_ne hI_nonneg (Ne.symm hI_ne)
    rw [Metric.tendsto_atTop] at hY_tendsto
    obtain ⟨N, hN⟩ := hY_tendsto (I / 2) (by linarith)
    have hYN_nonneg : 0 ≤ Y N := hI_nonneg.trans (hbound N)
    have hYN_lt : Y N < I / 2 := by
      have hdist := hN N le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hYN_nonneg] at hdist
    linarith [hbound N]
  have hsq_zero :
      (fun x => |f x| ^ 2) =ᵐ[volume.restrict s] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall (fun x => by positivity)) hfi).1 ?_
    simpa [I] using hI_zero
  filter_upwards [hsq_zero] with x hx
  have habs_zero : |f x| = 0 := by
    exact sq_eq_zero_iff.mp hx
  exact abs_eq_zero.mp habs_zero

omit [NeZero d] in
theorem integral_sq_halfBall_le_deGiorgiEnergySeq
    {u : E → ℝ} {x₀ : E} {lamStar : ℝ}
    (hLamStar : 0 < lamStar)
    (hStarInt :
      IntegrableOn (fun x => |positivePartSub u lamStar x| ^ 2)
        (Metric.ball x₀ (1 / 2 : ℝ)) volume)
    (hAint :
      ∀ n,
        IntegrableOn (fun x => |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2)
          (Metric.ball x₀ (deGiorgiRadius n)) volume) :
    ∀ n,
      ∫ x in Metric.ball x₀ (1 / 2 : ℝ), |positivePartSub u lamStar x| ^ 2 ∂volume ≤
        deGiorgiEnergySeq u x₀ lamStar n := by
  intro n
  have hs : Metric.ball x₀ (1 / 2 : ℝ) ⊆ Metric.ball x₀ (deGiorgiRadius n) := by
    exact Metric.ball_subset_ball (le_of_lt (deGiorgiRadius_gt_half n))
  have hbig_int_half :
      IntegrableOn (fun x => |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2)
        (Metric.ball x₀ (1 / 2 : ℝ)) volume :=
    (hAint n).mono_set hs
  have hpointwise :
      ∀ x ∈ Metric.ball x₀ (1 / 2 : ℝ),
        |positivePartSub u lamStar x| ^ 2 ≤
          |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2 := by
    intro x hx
    have hmono :
        positivePartSub u lamStar x ≤ positivePartSub u (deGiorgiLevel lamStar n) x := by
      exact positivePartSub_antitone (show deGiorgiLevel lamStar n ≤ lamStar by
        linarith [deGiorgiLevel_lt hLamStar n]) x
    have hsmall_nonneg : 0 ≤ positivePartSub u lamStar x := positivePartSub_nonneg
    have hbig_nonneg : 0 ≤ positivePartSub u (deGiorgiLevel lamStar n) x :=
      positivePartSub_nonneg
    have hsq :
        (positivePartSub u lamStar x) ^ 2 ≤
          (positivePartSub u (deGiorgiLevel lamStar n) x) ^ 2 := by
      nlinarith
    simpa [abs_of_nonneg hsmall_nonneg, abs_of_nonneg hbig_nonneg] using hsq
  have hmono_same_set :
      ∫ x in Metric.ball x₀ (1 / 2 : ℝ), |positivePartSub u lamStar x| ^ 2 ∂volume ≤
        ∫ x in Metric.ball x₀ (1 / 2 : ℝ),
          |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2 ∂volume := by
    refine integral_mono_ae hStarInt hbig_int_half ?_
    refine (ae_restrict_iff' (μ := volume) isOpen_ball.measurableSet).2 ?_
    filter_upwards with x hx
    exact hpointwise x hx
  have hnonneg :
      ∀ x, 0 ≤ |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2 := by
    intro x
    positivity
  have hmono_set :
      ∫ x in Metric.ball x₀ (1 / 2 : ℝ),
          |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2 ∂volume ≤
        ∫ x in Metric.ball x₀ (deGiorgiRadius n),
          |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2 ∂volume := by
    exact setIntegral_mono_set (hAint n) (ae_of_all _ hnonneg) (ae_of_all _ hs)
  calc
    ∫ x in Metric.ball x₀ (1 / 2 : ℝ), |positivePartSub u lamStar x| ^ 2 ∂volume
        ≤ ∫ x in Metric.ball x₀ (1 / 2 : ℝ),
            |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2 ∂volume := hmono_same_set
    _ ≤ ∫ x in Metric.ball x₀ (deGiorgiRadius n),
          |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2 ∂volume := hmono_set
    _ = deGiorgiEnergySeq u x₀ lamStar n := by
          simp [deGiorgiEnergySeq]

omit [NeZero d] in
theorem deGiorgiEnergySeq_zero_le_integral_sq_posPartZero_on_unitBall
    {u : E → ℝ} {x₀ : E} {lamStar : ℝ}
    (hLamStar : 0 < lamStar)
    (hA0Int :
      IntegrableOn (fun x => |positivePartSub u (deGiorgiLevel lamStar 0) x| ^ 2)
        (Metric.ball x₀ (deGiorgiRadius 0)) volume)
    (hposInt :
      IntegrableOn (fun x => |max (u x) 0| ^ 2)
        (Metric.ball x₀ 1) volume) :
    deGiorgiEnergySeq u x₀ lamStar 0 ≤
      ∫ x in Metric.ball x₀ 1, |max (u x) 0| ^ 2 ∂volume := by
  have hs : Metric.ball x₀ (deGiorgiRadius 0) ⊆ Metric.ball x₀ 1 := by
    exact Metric.ball_subset_ball (le_of_lt (deGiorgiRadius_lt_one 0))
  have hlev_nonneg : 0 ≤ deGiorgiLevel lamStar 0 := by
    dsimp [deGiorgiLevel, deGiorgiTail]
    nlinarith
  have hpointwise :
      ∀ x ∈ Metric.ball x₀ (deGiorgiRadius 0),
        |positivePartSub u (deGiorgiLevel lamStar 0) x| ^ 2 ≤ |max (u x) 0| ^ 2 := by
    intro x hx
    have hmono : positivePartSub u (deGiorgiLevel lamStar 0) x ≤ max (u x) 0 := by
      exact positivePartSub_le_posPartZero hlev_nonneg x
    have hsmall_nonneg : 0 ≤ positivePartSub u (deGiorgiLevel lamStar 0) x :=
      positivePartSub_nonneg
    have hbig_nonneg : 0 ≤ max (u x) 0 := le_max_right _ _
    have hsq :
        (positivePartSub u (deGiorgiLevel lamStar 0) x) ^ 2 ≤
          (max (u x) 0) ^ 2 := by
      nlinarith
    simpa [abs_of_nonneg hsmall_nonneg, abs_of_nonneg hbig_nonneg] using hsq
  have hbig_int_small :
      IntegrableOn (fun x => |max (u x) 0| ^ 2)
        (Metric.ball x₀ (deGiorgiRadius 0)) volume :=
    hposInt.mono_set hs
  have hmono_same_set :
      ∫ x in Metric.ball x₀ (deGiorgiRadius 0),
          |positivePartSub u (deGiorgiLevel lamStar 0) x| ^ 2 ∂volume ≤
        ∫ x in Metric.ball x₀ (deGiorgiRadius 0), |max (u x) 0| ^ 2 ∂volume := by
    refine integral_mono_ae hA0Int hbig_int_small ?_
    · refine (ae_restrict_iff' (μ := volume) isOpen_ball.measurableSet).2 ?_
      filter_upwards with x hx
      exact hpointwise x hx
  have hnonneg :
      ∀ x, 0 ≤ |max (u x) 0| ^ 2 := by
    intro x
    positivity
  have hmono_set :
      ∫ x in Metric.ball x₀ (deGiorgiRadius 0), |max (u x) 0| ^ 2 ∂volume ≤
        ∫ x in Metric.ball x₀ 1, |max (u x) 0| ^ 2 ∂volume := by
    exact setIntegral_mono_set hposInt (ae_of_all _ hnonneg) (ae_of_all _ hs)
  calc
    deGiorgiEnergySeq u x₀ lamStar 0
        = ∫ x in Metric.ball x₀ (deGiorgiRadius 0),
            |positivePartSub u (deGiorgiLevel lamStar 0) x| ^ 2 ∂volume := by
              simp [deGiorgiEnergySeq]
    _ ≤ ∫ x in Metric.ball x₀ (deGiorgiRadius 0), |max (u x) 0| ^ 2 ∂volume := hmono_same_set
    _ ≤ ∫ x in Metric.ball x₀ 1, |max (u x) 0| ^ 2 ∂volume := hmono_set

/-- Height constant for converting a unit-ball `L²` smallness condition into
the abstract initial De Giorgi recurrence threshold. This still depends on the
one-step coefficient `K`; later PDE-facing theorems will substitute the
specific `K` coming from pre-iteration. -/
noncomputable def CDeGiorgiSmallness (d : ℕ) (K : ℝ) : ℝ :=
  (K * (2 : ℝ) ^ (6 + 8 / (d : ℝ))) ^ ((d : ℝ) / 4) *
    (deGiorgiRecurrenceBase d) ^ (((d : ℝ) ^ 2) / 8)

omit [NeZero d] in
theorem C_DeGiorgiSmallness_pos
    {K : ℝ} (hK : 0 < K) :
    0 < CDeGiorgiSmallness d K := by
  rw [CDeGiorgiSmallness]
  have hA_pos : 0 < K * (2 : ℝ) ^ (6 + 8 / (d : ℝ)) := by
    positivity
  have hB_pos : 0 < deGiorgiRecurrenceBase d := by
    rw [deGiorgiRecurrenceBase]
    positivity
  exact mul_pos (Real.rpow_pos_of_pos hA_pos _) (Real.rpow_pos_of_pos hB_pos _)

omit [NeZero d] in
theorem C_DeGiorgiSmallness_mono
    {K₁ K₂ : ℝ} (hK₁_nonneg : 0 ≤ K₁) (hK : K₁ ≤ K₂) :
    CDeGiorgiSmallness d K₁ ≤ CDeGiorgiSmallness d K₂ := by
  rw [CDeGiorgiSmallness, CDeGiorgiSmallness]
  have hpow_nonneg : 0 ≤ (2 : ℝ) ^ (6 + 8 / (d : ℝ)) := by
    positivity
  have harg_le :
      K₁ * (2 : ℝ) ^ (6 + 8 / (d : ℝ)) ≤
        K₂ * (2 : ℝ) ^ (6 + 8 / (d : ℝ)) :=
    mul_le_mul_of_nonneg_right hK hpow_nonneg
  have hexp_nonneg : 0 ≤ (d : ℝ) / 4 := by
    positivity
  have hrpow :
      (K₁ * (2 : ℝ) ^ (6 + 8 / (d : ℝ))) ^ ((d : ℝ) / 4) ≤
        (K₂ * (2 : ℝ) ^ (6 + 8 / (d : ℝ))) ^ ((d : ℝ) / 4) := by
    exact Real.rpow_le_rpow (mul_nonneg hK₁_nonneg hpow_nonneg) harg_le hexp_nonneg
  have hbase_nonneg :
      0 ≤ (deGiorgiRecurrenceBase d) ^ (((d : ℝ) ^ 2) / 8) := by
    have hbase_pos : 0 < deGiorgiRecurrenceBase d := by
      rw [deGiorgiRecurrenceBase]
      positivity
    exact (Real.rpow_pos_of_pos hbase_pos _).le
  exact mul_le_mul_of_nonneg_right hrpow hbase_nonneg

omit [NeZero d] in
theorem C_DeGiorgiSmallness_mul_right
    {K t : ℝ} (hK : 0 ≤ K) (ht : 0 ≤ t) :
    CDeGiorgiSmallness d (K * t) =
      CDeGiorgiSmallness d K * t ^ ((d : ℝ) / 4) := by
  rw [CDeGiorgiSmallness, CDeGiorgiSmallness]
  have hpow_nonneg : 0 ≤ (2 : ℝ) ^ (6 + 8 / (d : ℝ)) := by
    positivity
  have hKt_nonneg : 0 ≤ K * (2 : ℝ) ^ (6 + 8 / (d : ℝ)) := by
    exact mul_nonneg hK hpow_nonneg
  calc
    (((K * t) * (2 : ℝ) ^ (6 + 8 / (d : ℝ))) ^ ((d : ℝ) / 4)) *
            (deGiorgiRecurrenceBase d) ^ (((d : ℝ) ^ 2) / 8)
            = (((K * (2 : ℝ) ^ (6 + 8 / (d : ℝ))) * t) ^ ((d : ℝ) / 4)) *
                (deGiorgiRecurrenceBase d) ^ (((d : ℝ) ^ 2) / 8) := by
            congr 1
            ring_nf
    _ = ((K * (2 : ℝ) ^ (6 + 8 / (d : ℝ))) ^ ((d : ℝ) / 4) *
            t ^ ((d : ℝ) / 4)) *
            (deGiorgiRecurrenceBase d) ^ (((d : ℝ) ^ 2) / 8) := by
            rw [Real.mul_rpow hKt_nonneg ht]
    _ = (((K * (2 : ℝ) ^ (6 + 8 / (d : ℝ))) ^ ((d : ℝ) / 4)) *
          (deGiorgiRecurrenceBase d) ^ (((d : ℝ) ^ 2) / 8)) *
          t ^ ((d : ℝ) / 4) := by
            ring

omit [NeZero d] in
/-- Positive-energy height threshold on the unit ball with the exact
De Giorgi smallness constant. -/
theorem deGiorgi_exact_height_threshold_on_unitBall
    {u : E → ℝ} {K : ℝ}
    (hK : 0 < K)
    (hI₀_pos :
      0 < ∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ 2 ∂volume) :
    0 < CDeGiorgiSmallness d K *
      Real.sqrt (∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ 2 ∂volume) := by
  exact mul_pos
    (C_DeGiorgiSmallness_pos (d := d) hK)
    (Real.sqrt_pos.2 hI₀_pos)

/-- One step on arbitrary concentric balls. Taking the limit in the cutoff
bound keeps the full radius gap. Neither a smooth approximation nor a
prior choice of weak gradients is required. -/
theorem IsSubsolution.integral_positivePartSub_step
    {x₀ : E} {r s θ lam : ℝ} {u : E → ℝ} {A : EllipticCoeff d (Metric.ball x₀ s)}
    (hd : 2 < (d : ℝ)) (hr : 0 < r) (hrs : r < s) (hl : θ < lam)
    (h : IsSubsolution A u) :
    (∫ x in Metric.ball x₀ r, |positivePartSub u lam x| ^ 2) ≤
      (CGns d 2) ^ 2 * (8 * (ellipticityRatio A + 1)) /
        ((s - r) ^ 2 * (lam - θ) ^ (4 / (d : ℝ))) *
        (∫ x in Metric.ball x₀ s, |positivePartSub u θ x| ^ 2) ^ (1 + 2 / (d : ℝ)) := by
  let I := ∫ x in Metric.ball x₀ s, |positivePartSub u θ x| ^ 2
  have hi : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  have hg := sub_pos.mpr hl
  let g (C : ℝ) := (CGns d 2) ^ 2 * (8 * (ellipticityRatio A + 1) * C ^ 2) *
    ((((lam - θ) ^ 2)⁻¹ * I) ^ (2 / (d : ℝ))) * I
  have hstep : (∫ x in Metric.ball x₀ r, |positivePartSub u lam x| ^ 2) ≤ g (s - r)⁻¹ := by
    refine SmoothCutoff.le_of_forall_contDiff_on_concentric_balls x₀ hr hrs
      (g := g) (by unfold g; fun_prop) ?_
    intro η C hs hn h1 hb hc hdη ht
    exact deGiorgi_preiter_on_concentricBalls hd A hr hrs h h.1.someWitness
      hl hs hn h1 hb hc hdη ht
  have he : (((lam - θ) ^ 2)⁻¹) ^ (2 / (d : ℝ)) = ((lam - θ) ^ (4 / (d : ℝ)))⁻¹ := by
    rw [Real.inv_rpow (sq_nonneg _), ← Real.rpow_natCast_mul hg.le]
    congr 2
    push_cast
    ring
  refine hstep.trans_eq ?_
  change g (s - r)⁻¹ = _ * I ^ (1 + 2 / (d : ℝ))
  unfold g
  rw [Real.mul_rpow (inv_nonneg.mpr (sq_nonneg _)) hi, he, Real.rpow_one_add' hi (by positivity),
    inv_pow]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Coefficient for the canonical sequence. The additive one ensures strict
positivity also in dimensions outside the embedding range. -/
noncomputable def KDeGiorgiSubsolution
    (d : ℕ) [NeZero d]
    (A : EllipticCoeff d (Metric.ball (0 : AmbientSpace d) 1)) : ℝ :=
  (CGns d 2) ^ 2 * (8 * (ellipticityRatio A + 1)) + 1

theorem K_DeGiorgi_subsolution_pos
    (A : EllipticCoeff d (Metric.ball (0 : E) 1)) :
    0 < KDeGiorgiSubsolution d A := by
  rw [KDeGiorgiSubsolution]
  have := A.ellipticityRatio_nonneg
  positivity

noncomputable def CDeGiorgiSubsolution
    (d : ℕ) [NeZero d]
    (A : EllipticCoeff d (Metric.ball (0 : AmbientSpace d) 1)) : ℝ :=
  CDeGiorgiSmallness d (KDeGiorgiSubsolution d A)

theorem C_DeGiorgi_subsolution_pos
    (A : EllipticCoeff d (Metric.ball (0 : E) 1)) :
    0 < CDeGiorgiSubsolution d A := by
  rw [CDeGiorgiSubsolution]
  exact C_DeGiorgiSmallness_pos (d := d) (K_DeGiorgi_subsolution_pos (d := d) A)

theorem deGiorgi_iteration_package_on_unitBall_of_subsolution
    (hd : 2 < (d : ℝ))
    (A : EllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ}
    (hsub : IsSubsolution A u) :
    0 < KDeGiorgiSubsolution d A ∧
      ∀ {lamStar : ℝ}, 0 < lamStar →
        IntegrableOn (fun x => |positivePartSub u lamStar x| ^ 2)
          (Metric.ball (0 : E) (1 / 2 : ℝ)) volume ∧
        (∀ n,
          IntegrableOn (fun x => |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2)
            (Metric.ball (0 : E) (deGiorgiRadius n)) volume) ∧
        (∀ n,
          deGiorgiEnergySeq u (0 : E) lamStar (n + 1) ≤
            KDeGiorgiSubsolution d A /
              ((deGiorgiRadius n - deGiorgiRadius (n + 1)) ^ 2 *
                (deGiorgiLevel lamStar (n + 1) - deGiorgiLevel lamStar n) ^ (4 / (d : ℝ))) *
              deGiorgiEnergySeq u (0 : E) lamStar n ^ (1 + 2 / (d : ℝ))) := by
  let hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1) :=
    DeGiorgi.MemW1p.someWitness (isSubsolution_memW1p hsub)
  refine ⟨K_DeGiorgi_subsolution_pos A, ?_⟩
  intro lamStar hLamStar
  have hi (k : ℝ) {r : ℝ} (hr : r ≤ 1) :
      IntegrableOn (fun x => |positivePartSub u k x| ^ 2) (Metric.ball (0 : E) r) := by
    refine IntegrableOn.mono_set ?_ (Metric.ball_subset_ball hr)
    simpa [IntegrableOn] using (hu1.posPartSubOnBall k).memLp.integrable_sq
  refine ⟨hi _ (by norm_num), fun n => hi _ (deGiorgiRadius_lt_one n).le, fun n => ?_⟩
  have hr : 0 < deGiorgiRadius (n + 1) := lt_trans (by norm_num) (deGiorgiRadius_gt_half _)
  have hrs : deGiorgiRadius (n + 1) < deGiorgiRadius n := by
    rw [← sub_pos, deGiorgiRadius_gap]
    positivity
  have hl : deGiorgiLevel lamStar n < deGiorgiLevel lamStar (n + 1) := by
    rw [← sub_pos, deGiorgiLevel_gap]
    positivity
  have h := hsub.restrict Metric.isOpen_ball (Metric.ball_subset_ball (deGiorgiRadius_lt_one n).le)
  refine (h.integral_positivePartSub_step hd hr hrs hl).trans ?_
  have hI : 0 ≤ deGiorgiEnergySeq u (0 : E) lamStar n := integral_nonneg fun _ => sq_nonneg _
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ ?_) (Real.rpow_nonneg hI _)
  · exact le_add_of_nonneg_right zero_le_one
  · exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (sub_nonneg.mpr hl.le) _)


theorem deGiorgi_initial_energy_small_of_height_bound
    {K lamStar I₀ : ℝ}
    (hK : 0 < K) (hLamStar : 0 < lamStar)
    (hI₀_nonneg : 0 ≤ I₀)
    (hheight :
      CDeGiorgiSmallness d K * Real.sqrt I₀ ≤ lamStar) :
    I₀ ≤
      (deGiorgiRecurrenceCoeff d K lamStar) ^ (-(1 : ℝ) / (2 / (d : ℝ))) *
        (deGiorgiRecurrenceBase d) ^ (-(1 : ℝ) / (2 / (d : ℝ)) ^ 2) := by
  have hd_pos : 0 < (d : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hd_ne : (d : ℝ) ≠ 0 := by linarith
  let A : ℝ := K * (2 : ℝ) ^ (6 + 8 / (d : ℝ))
  let B : ℝ := deGiorgiRecurrenceBase d
  have hA_pos : 0 < A := by
    dsimp [A]
    positivity
  have hB_pos : 0 < B := by
    dsimp [B, deGiorgiRecurrenceBase]
    positivity
  have hSmall_pos : 0 < CDeGiorgiSmallness d K := by
    rw [CDeGiorgiSmallness]
    exact mul_pos (Real.rpow_pos_of_pos hA_pos _) (Real.rpow_pos_of_pos hB_pos _)
  have hSmall_nonneg : 0 ≤ CDeGiorgiSmallness d K := by
    exact hSmall_pos.le
  have hheight_sq :
      (CDeGiorgiSmallness d K * Real.sqrt I₀) ^ 2 ≤ lamStar ^ 2 := by
    exact sq_le_sq' (by nlinarith [hLamStar.le, hSmall_nonneg, Real.sqrt_nonneg I₀]) hheight
  have hsq :
      (CDeGiorgiSmallness d K) ^ 2 * I₀ ≤ lamStar ^ 2 := by
    nlinarith [hheight_sq, Real.sq_sqrt hI₀_nonneg]
  have hE1 : (-(1 : ℝ) / (2 / (d : ℝ))) = -((d : ℝ) / 2) := by
    field_simp [hd_ne]
  have hE2 : (-(1 : ℝ) / (2 / (d : ℝ)) ^ 2) = -(((d : ℝ) ^ 2) / 4) := by
    field_simp [hd_ne]
    ring_nf
  have hAsq :
      A ^ ((d : ℝ) / 4) * A ^ ((d : ℝ) / 4) = A ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_add hA_pos]
    congr 1
    ring
  have hBsq :
      B ^ (((d : ℝ) ^ 2) / 8) * B ^ (((d : ℝ) ^ 2) / 8) = B ^ (((d : ℝ) ^ 2) / 4) := by
    rw [← Real.rpow_add hB_pos]
    congr 1
    ring
  have hcoeff :
      (A * lamStar ^ (-(4 / (d : ℝ)))) ^ (-((d : ℝ) / 2)) =
        A ^ (-((d : ℝ) / 2)) * (lamStar ^ (-(4 / (d : ℝ)))) ^ (-((d : ℝ) / 2)) := by
    rw [Real.mul_rpow hA_pos.le (by positivity)]
  have hlam :
      (lamStar ^ (-(4 / (d : ℝ)))) ^ (-((d : ℝ) / 2)) = lamStar ^ (2 : ℝ) := by
    rw [← Real.rpow_mul hLamStar.le]
    congr 1
    field_simp [hd_ne]
    ring_nf
  have hA_cancel :
      A ^ ((d : ℝ) / 2) * A ^ (-((d : ℝ) / 2)) = 1 := by
    rw [← Real.rpow_add hA_pos]
    rw [show (d : ℝ) / 2 + -((d : ℝ) / 2) = 0 by ring, Real.rpow_zero]
  have hB_cancel :
      B ^ (((d : ℝ) ^ 2) / 4) * B ^ (-(((d : ℝ) ^ 2) / 4)) = 1 := by
    rw [← Real.rpow_add hB_pos]
    rw [show ((d : ℝ) ^ 2) / 4 + -(((d : ℝ) ^ 2) / 4) = 0 by ring, Real.rpow_zero]
  have hthreshold :
      (CDeGiorgiSmallness d K) ^ 2 *
          ((deGiorgiRecurrenceCoeff d K lamStar) ^ (-(1 : ℝ) / (2 / (d : ℝ))) *
            (deGiorgiRecurrenceBase d) ^ (-(1 : ℝ) / (2 / (d : ℝ)) ^ 2)) =
        lamStar ^ 2 := by
    rw [CDeGiorgiSmallness, deGiorgiRecurrenceCoeff, hE1, hE2]
    change (A ^ ((d : ℝ) / 4) * B ^ (((d : ℝ) ^ 2) / 8)) ^ 2 *
          ((A * lamStar ^ (-(4 / (d : ℝ)))) ^ (-((d : ℝ) / 2)) *
            B ^ (-(((d : ℝ) ^ 2) / 4))) =
        lamStar ^ 2
    rw [pow_two, hcoeff, hlam]
    calc
      (A ^ ((d : ℝ) / 4) * B ^ (((d : ℝ) ^ 2) / 8)) *
            (A ^ ((d : ℝ) / 4) * B ^ (((d : ℝ) ^ 2) / 8)) *
          (A ^ (-((d : ℝ) / 2)) * lamStar ^ (2 : ℝ) * B ^ (-(((d : ℝ) ^ 2) / 4)))
          =
            (A ^ ((d : ℝ) / 4) * A ^ ((d : ℝ) / 4)) *
              (B ^ (((d : ℝ) ^ 2) / 8) * B ^ (((d : ℝ) ^ 2) / 8)) *
              (A ^ (-((d : ℝ) / 2)) * lamStar ^ (2 : ℝ) * B ^ (-(((d : ℝ) ^ 2) / 4))) := by
            ring
      _ =
            A ^ ((d : ℝ) / 2) * B ^ (((d : ℝ) ^ 2) / 4) *
              (A ^ (-((d : ℝ) / 2)) * lamStar ^ (2 : ℝ) * B ^ (-(((d : ℝ) ^ 2) / 4))) := by
            rw [hAsq, hBsq]
      _ =
            (A ^ ((d : ℝ) / 2) * A ^ (-((d : ℝ) / 2))) *
              (B ^ (((d : ℝ) ^ 2) / 4) * B ^ (-(((d : ℝ) ^ 2) / 4))) *
              lamStar ^ (2 : ℝ) := by
            ring
      _ = lamStar ^ 2 := by
            rw [hA_cancel, hB_cancel]
            simp
  have hgoal_mul :
      (CDeGiorgiSmallness d K) ^ 2 * I₀ ≤
        (CDeGiorgiSmallness d K) ^ 2 *
          ((deGiorgiRecurrenceCoeff d K lamStar) ^ (-(1 : ℝ) / (2 / (d : ℝ))) *
            (deGiorgiRecurrenceBase d) ^ (-(1 : ℝ) / (2 / (d : ℝ)) ^ 2)) := by
    calc
      (CDeGiorgiSmallness d K) ^ 2 * I₀ ≤ lamStar ^ 2 := hsq
      _ = (CDeGiorgiSmallness d K) ^ 2 *
            ((deGiorgiRecurrenceCoeff d K lamStar) ^ (-(1 : ℝ) / (2 / (d : ℝ))) *
              (deGiorgiRecurrenceBase d) ^ (-(1 : ℝ) / (2 / (d : ℝ)) ^ 2)) := by
            symm
            exact hthreshold
  have hSmall_sq_pos : 0 < (CDeGiorgiSmallness d K) ^ 2 := by
    positivity
  exact le_of_mul_le_mul_left hgoal_mul hSmall_sq_pos

/-- Quantitative constant for the final De Giorgi `L² → L∞` theorem.

The current choice is a simple global normalization compatible with the
preceding pre-iteration bounds and height-threshold lemma. -/
noncomputable def CDeGiorgi (d : ℕ) [NeZero d] : ℝ :=
  (CGns d 2) ^ 2

omit [NeZero d] in
/-- Small-data De Giorgi endpoint: if the canonical De Giorgi energy sequence
tends to zero, then the final truncation vanishes almost everywhere on the
half-ball. This is the formally correct endpoint available from the current
Chapter 05 infrastructure before any representative/continuity upgrade. -/
theorem linfty_subsolution_DeGiorgi_ae_zero_of_smallness
    {u : E → ℝ} {x₀ : E} {K lamStar : ℝ}
    (hd : 2 < (d : ℝ))
    (hK : 0 < K) (hLamStar : 0 < lamStar)
    (hStarInt :
      IntegrableOn (fun x => |positivePartSub u lamStar x| ^ 2)
        (Metric.ball x₀ (1 / 2 : ℝ)) volume)
    (hAint :
      ∀ n,
        IntegrableOn (fun x => |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2)
          (Metric.ball x₀ (deGiorgiRadius n)) volume)
    (hpre :
      ∀ n,
        deGiorgiEnergySeq u x₀ lamStar (n + 1) ≤
          K / ((deGiorgiRadius n - deGiorgiRadius (n + 1)) ^ 2 *
            (deGiorgiLevel lamStar (n + 1) - deGiorgiLevel lamStar n) ^ (4 / (d : ℝ))) *
          deGiorgiEnergySeq u x₀ lamStar n ^ (1 + 2 / (d : ℝ)))
    (hsmall :
      deGiorgiEnergySeq u x₀ lamStar 0 ≤
        (deGiorgiRecurrenceCoeff d K lamStar) ^ (-(1 : ℝ) / (2 / (d : ℝ))) *
          (deGiorgiRecurrenceBase d) ^ (-(1 : ℝ) / (2 / (d : ℝ)) ^ 2)) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ (1 / 2 : ℝ))),
      positivePartSub u lamStar x = 0 := by
  have hA_nonneg : ∀ n, 0 ≤ deGiorgiEnergySeq u x₀ lamStar n := by
    intro n
    simp only [deGiorgiEnergySeq]
    refine integral_nonneg ?_
    intro x
    positivity
  have hvanish :
      Tendsto (deGiorgiEnergySeq u x₀ lamStar) atTop (nhds 0) :=
    deGiorgi_preiter_vanishing hd hK hLamStar hA_nonneg hpre hsmall
  exact ae_eq_zero_of_forall_setIntegral_sq_le_of_tendsto_zero hStarInt
    (integral_sq_halfBall_le_deGiorgiEnergySeq hLamStar hStarInt hAint) hvanish

omit [NeZero d] in
/-- A.e. `L∞` bound on the half-ball in the small-data De Giorgi regime. -/
theorem linfty_subsolution_DeGiorgi_ae_of_smallness
    {u : E → ℝ} {x₀ : E} {K lamStar : ℝ}
    (hd : 2 < (d : ℝ))
    (hK : 0 < K) (hLamStar : 0 < lamStar)
    (hStarInt :
      IntegrableOn (fun x => |positivePartSub u lamStar x| ^ 2)
        (Metric.ball x₀ (1 / 2 : ℝ)) volume)
    (hAint :
      ∀ n,
        IntegrableOn (fun x => |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2)
          (Metric.ball x₀ (deGiorgiRadius n)) volume)
    (hpre :
      ∀ n,
        deGiorgiEnergySeq u x₀ lamStar (n + 1) ≤
          K / ((deGiorgiRadius n - deGiorgiRadius (n + 1)) ^ 2 *
            (deGiorgiLevel lamStar (n + 1) - deGiorgiLevel lamStar n) ^ (4 / (d : ℝ))) *
          deGiorgiEnergySeq u x₀ lamStar n ^ (1 + 2 / (d : ℝ)))
    (hsmall :
      deGiorgiEnergySeq u x₀ lamStar 0 ≤
        (deGiorgiRecurrenceCoeff d K lamStar) ^ (-(1 : ℝ) / (2 / (d : ℝ))) *
          (deGiorgiRecurrenceBase d) ^ (-(1 : ℝ) / (2 / (d : ℝ)) ^ 2)) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ (1 / 2 : ℝ))),
      max (u x) 0 ≤ lamStar := by
  filter_upwards
    [linfty_subsolution_DeGiorgi_ae_zero_of_smallness
      hd hK hLamStar hStarInt hAint hpre hsmall] with x hx
  have hux : u x ≤ lamStar := le_of_positivePartSub_eq_zero hx
  exact max_le_iff.mpr ⟨hux, hLamStar.le⟩

omit [NeZero d] in
/-- Unit-ball smallness packaging for the De Giorgi endpoint.

This is the direct successor to the raw `hsmall`-based theorem: instead of
assuming a bound on the abstract initial De Giorgi energy `A₀`, it is enough to
assume the same recurrence threshold for the concrete unit-ball quantity
`∫_{B₁} (u₊)^2`. The radius/level bookkeeping then supplies the `A₀` bound
automatically. -/
theorem linfty_subsolution_DeGiorgi_ae_of_unitBall_initial_energy_smallness
    {u : E → ℝ} {x₀ : E} {K lamStar : ℝ}
    (hd : 2 < (d : ℝ))
    (hK : 0 < K) (hLamStar : 0 < lamStar)
    (hposInt :
      IntegrableOn (fun x => |max (u x) 0| ^ 2)
        (Metric.ball x₀ 1) volume)
    (hStarInt :
      IntegrableOn (fun x => |positivePartSub u lamStar x| ^ 2)
        (Metric.ball x₀ (1 / 2 : ℝ)) volume)
    (hAint :
      ∀ n,
        IntegrableOn (fun x => |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2)
          (Metric.ball x₀ (deGiorgiRadius n)) volume)
    (hpre :
      ∀ n,
        deGiorgiEnergySeq u x₀ lamStar (n + 1) ≤
          K / ((deGiorgiRadius n - deGiorgiRadius (n + 1)) ^ 2 *
            (deGiorgiLevel lamStar (n + 1) - deGiorgiLevel lamStar n) ^ (4 / (d : ℝ))) *
          deGiorgiEnergySeq u x₀ lamStar n ^ (1 + 2 / (d : ℝ)))
    (hsmall0 :
      ∫ x in Metric.ball x₀ 1, |max (u x) 0| ^ 2 ∂volume ≤
        (deGiorgiRecurrenceCoeff d K lamStar) ^ (-(1 : ℝ) / (2 / (d : ℝ))) *
          (deGiorgiRecurrenceBase d) ^ (-(1 : ℝ) / (2 / (d : ℝ)) ^ 2)) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ (1 / 2 : ℝ))),
      max (u x) 0 ≤ lamStar := by
  have hsmall :
      deGiorgiEnergySeq u x₀ lamStar 0 ≤
        (deGiorgiRecurrenceCoeff d K lamStar) ^ (-(1 : ℝ) / (2 / (d : ℝ))) *
          (deGiorgiRecurrenceBase d) ^ (-(1 : ℝ) / (2 / (d : ℝ)) ^ 2) := by
    exact
      (deGiorgiEnergySeq_zero_le_integral_sq_posPartZero_on_unitBall hLamStar (hAint 0)
        hposInt).trans
        hsmall0
  exact linfty_subsolution_DeGiorgi_ae_of_smallness
    hd hK hLamStar hStarInt hAint hpre hsmall

/-- Height-threshold version of the De Giorgi endpoint.

Once the PDE-facing one-step estimate is supplied, a lower bound for `lamStar`
of the form `C(d,K) * sqrt(∫_{B₁} (u₊)^2)` yields the a.e. half-ball `L∞`
bound. -/
theorem linfty_subsolution_DeGiorgi_ae_of_unitBall_height_bound
    {u : E → ℝ} {x₀ : E} {K lamStar : ℝ}
    (hd : 2 < (d : ℝ))
    (hK : 0 < K) (hLamStar : 0 < lamStar)
    (hposInt :
      IntegrableOn (fun x => |max (u x) 0| ^ 2)
        (Metric.ball x₀ 1) volume)
    (hStarInt :
      IntegrableOn (fun x => |positivePartSub u lamStar x| ^ 2)
        (Metric.ball x₀ (1 / 2 : ℝ)) volume)
    (hAint :
      ∀ n,
        IntegrableOn (fun x => |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2)
          (Metric.ball x₀ (deGiorgiRadius n)) volume)
    (hpre :
      ∀ n,
        deGiorgiEnergySeq u x₀ lamStar (n + 1) ≤
          K / ((deGiorgiRadius n - deGiorgiRadius (n + 1)) ^ 2 *
            (deGiorgiLevel lamStar (n + 1) - deGiorgiLevel lamStar n) ^ (4 / (d : ℝ))) *
          deGiorgiEnergySeq u x₀ lamStar n ^ (1 + 2 / (d : ℝ)))
    (hheight :
      CDeGiorgiSmallness d K *
        Real.sqrt (∫ x in Metric.ball x₀ 1, |max (u x) 0| ^ 2 ∂volume) ≤
          lamStar) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ (1 / 2 : ℝ))),
      max (u x) 0 ≤ lamStar := by
  have hI₀_nonneg :
      0 ≤ ∫ x in Metric.ball x₀ 1, |max (u x) 0| ^ 2 ∂volume := by
    refine integral_nonneg ?_
    intro x
    positivity
  have hsmall0 :
      ∫ x in Metric.ball x₀ 1, |max (u x) 0| ^ 2 ∂volume ≤
        (deGiorgiRecurrenceCoeff d K lamStar) ^ (-(1 : ℝ) / (2 / (d : ℝ))) *
          (deGiorgiRecurrenceBase d) ^ (-(1 : ℝ) / (2 / (d : ℝ)) ^ 2) :=
    deGiorgi_initial_energy_small_of_height_bound hK hLamStar hI₀_nonneg hheight
  exact linfty_subsolution_DeGiorgi_ae_of_unitBall_initial_energy_smallness
    hd hK hLamStar hposInt hStarInt hAint hpre hsmall0

/-- De Giorgi `L∞` bound for subsolutions on the unit ball.

The positive part is bounded almost everywhere on the half-ball by an explicit
coefficient-dependent constant times the `L²` size of `u₊` on `B₁`. The result
is stated as an a.e. bound rather than a pointwise supremum bound, since the
representative/continuity upgrade comes later in the theory. -/
theorem linfty_subsolution_DeGiorgi
    (hd : 2 < (d : ℝ))
    (A : EllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ}
    (hsub : IsSubsolution A u)
    (hposInt :
      IntegrableOn (fun x => |max (u x) 0| ^ 2)
        (Metric.ball (0 : E) 1) volume) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))),
      max (u x) 0 ≤
        CDeGiorgiSubsolution d A *
          Real.sqrt (∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ 2 ∂volume) := by
  let I₀ : ℝ := ∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ 2 ∂volume
  have hI₀_nonneg : 0 ≤ I₀ := by
    dsimp [I₀]
    refine integral_nonneg ?_
    intro x
    positivity
  obtain ⟨hK, hiter⟩ :=
    deGiorgi_iteration_package_on_unitBall_of_subsolution (d := d) hd A hsub
  by_cases hI₀_zero : I₀ = 0
  · have hposInt_half :
        IntegrableOn (fun x => |max (u x) 0| ^ 2)
          (Metric.ball (0 : E) (1 / 2 : ℝ)) volume :=
      hposInt.mono_set (Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1))
    have hnonneg : ∀ x, 0 ≤ |max (u x) 0| ^ 2 := by
      intro x
      positivity
    have hbound_half :
        ∀ n : ℕ,
          ∫ x in Metric.ball (0 : E) (1 / 2 : ℝ), |max (u x) 0| ^ 2 ∂volume ≤ (0 : ℝ) := by
      intro n
      calc
        ∫ x in Metric.ball (0 : E) (1 / 2 : ℝ), |max (u x) 0| ^ 2 ∂volume
            ≤ ∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ 2 ∂volume := by
                exact setIntegral_mono_set hposInt (ae_of_all _ hnonneg)
                  (ae_of_all _ (Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1)))
        _ = 0 := by
              simpa [I₀] using hI₀_zero
    have hzero_ae :
        ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))), max (u x) 0 = 0 := by
      refine ae_eq_zero_of_forall_setIntegral_sq_le_of_tendsto_zero hposInt_half hbound_half ?_
      exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0))
    filter_upwards [hzero_ae] with x hx
    have hrhs_zero :
        CDeGiorgiSubsolution d A * Real.sqrt I₀ = 0 := by
      simp [I₀, hI₀_zero]
    rw [hrhs_zero]
    simp [hx]
  · have hI₀_pos : 0 < I₀ := lt_of_le_of_ne hI₀_nonneg (by simpa [eq_comm] using hI₀_zero)
    let lamStar : ℝ := CDeGiorgiSubsolution d A * Real.sqrt I₀
    have hLamStar : 0 < lamStar := by
      dsimp [lamStar, I₀]
      exact deGiorgi_exact_height_threshold_on_unitBall
        (d := d) (K := KDeGiorgiSubsolution d A) hK hI₀_pos
    obtain ⟨hStarInt, htail⟩ := hiter hLamStar
    obtain ⟨hAint, hpre⟩ := htail
    simpa [lamStar, I₀] using
      (linfty_subsolution_DeGiorgi_ae_of_unitBall_height_bound
        (d := d) (u := u) (x₀ := (0 : E)) (K := KDeGiorgiSubsolution d A)
        (lamStar := lamStar) hd hK hLamStar hposInt hStarInt hAint hpre
        (by simp [lamStar, I₀, CDeGiorgiSubsolution]))

/-- Existence of a threshold realizing the De Giorgi `L∞` estimate. -/
theorem linfty_subsolution_DeGiorgi_exists_threshold
    (hd : 2 < (d : ℝ))
    (A : EllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ}
    (hsub : IsSubsolution A u)
    (hposInt :
      IntegrableOn (fun x => |max (u x) 0| ^ 2)
        (Metric.ball (0 : E) 1) volume) :
    ∃ lamStar : ℝ,
      0 < lamStar ∧
      CDeGiorgiSubsolution d A *
        Real.sqrt (∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ 2 ∂volume) ≤
          lamStar ∧
      ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))),
        max (u x) 0 ≤ lamStar := by
  let I₀ : ℝ := ∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ 2 ∂volume
  have hI₀_nonneg : 0 ≤ I₀ := by
    dsimp [I₀]
    refine integral_nonneg ?_
    intro x
    positivity
  have hbound := linfty_subsolution_DeGiorgi (d := d) hd A hsub hposInt
  by_cases hI₀_zero : I₀ = 0
  · refine ⟨1, by norm_num, ?_, ?_⟩
    · have hsmall_zero :
          CDeGiorgiSubsolution d A * Real.sqrt I₀ = 0 := by
        simp [I₀, hI₀_zero]
      rw [hsmall_zero]
      norm_num
    · filter_upwards [hbound] with x hx
      have hsqrt_zero :
          Real.sqrt (∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ 2 ∂volume) = 0 := by
        rw [show (∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ 2 ∂volume) = I₀ by rfl, hI₀_zero]
        simp
      have hsmall_zero' :
          CDeGiorgiSubsolution d A *
              Real.sqrt (∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ 2 ∂volume) = 0 := by
        rw [hsqrt_zero]
        ring
      have hx_pair :
          u x ≤
              CDeGiorgiSubsolution d A *
                Real.sqrt (∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ 2 ∂volume) ∧
            0 ≤
              CDeGiorgiSubsolution d A *
                Real.sqrt (∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ 2 ∂volume) := by
        simpa using hx
      rw [hsmall_zero'] at hx_pair
      have hx_zero : max (u x) 0 ≤ 0 := by
        exact max_le_iff.mpr ⟨hx_pair.1, le_rfl⟩
      linarith
  · let lamStar : ℝ := CDeGiorgiSubsolution d A * Real.sqrt I₀
    have hLamStar : 0 < lamStar := by
      have hI₀_pos : 0 < I₀ := lt_of_le_of_ne hI₀_nonneg (by simpa [eq_comm] using hI₀_zero)
      dsimp [lamStar, I₀]
      exact deGiorgi_exact_height_threshold_on_unitBall
        (d := d) (K := KDeGiorgiSubsolution d A)
        (K_DeGiorgi_subsolution_pos (d := d) A) hI₀_pos
    refine ⟨lamStar, hLamStar, le_rfl, ?_⟩
    simpa [lamStar, I₀] using hbound

noncomputable def KDeGiorgiSubsolutionNormalized
    (d : ℕ) [NeZero d] : ℝ :=
  2 * (CGns d 2) ^ 2 * 8 + 1

theorem K_DeGiorgi_subsolution_normalized_pos :
    0 < KDeGiorgiSubsolutionNormalized d := by
  rw [KDeGiorgiSubsolutionNormalized]
  positivity

noncomputable def CDeGiorgiSubsolutionNormalized
    (d : ℕ) [NeZero d] : ℝ :=
  CDeGiorgiSmallness d (KDeGiorgiSubsolutionNormalized d)

theorem C_DeGiorgi_subsolution_le_normalized
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1)) :
    CDeGiorgiSubsolution d A.1 ≤
      CDeGiorgiSubsolutionNormalized d * A.1.Λ ^ ((d : ℝ) / 4) := by
  let c : ℝ := (CGns d 2) ^ 2 * 8
  have hc_nonneg : 0 ≤ c := by
    dsimp [c]
    positivity
  have hΛ_ge_one : 1 ≤ A.1.Λ := by
    simpa [A.2] using A.1.hΛ
  have hratio_eq : ellipticityRatio A.1 = A.1.Λ := by
    exact NormalizedEllipticCoeff.ellipticityRatio_eq_Λ (A := A)
  have hK_formula :
      KDeGiorgiSubsolution d A.1 = c * (A.1.Λ + 1) + 1 := by
    rw [KDeGiorgiSubsolution, hratio_eq]
    dsimp [c]
    ring
  have hK0_formula :
      KDeGiorgiSubsolutionNormalized d = 2 * c + 1 := by
    rw [KDeGiorgiSubsolutionNormalized]
    dsimp [c]
    ring
  have hK_le :
      KDeGiorgiSubsolution d A.1 ≤
        KDeGiorgiSubsolutionNormalized d * A.1.Λ := by
    rw [hK_formula, hK0_formula]
    nlinarith
  have hmono :
      CDeGiorgiSubsolution d A.1 ≤
        CDeGiorgiSmallness d (KDeGiorgiSubsolutionNormalized d * A.1.Λ) := by
    rw [CDeGiorgiSubsolution]
    exact C_DeGiorgiSmallness_mono (d := d)
      (K_DeGiorgi_subsolution_pos (d := d) A.1).le hK_le
  calc
    CDeGiorgiSubsolution d A.1 ≤
        CDeGiorgiSmallness d (KDeGiorgiSubsolutionNormalized d * A.1.Λ) := hmono
    _ = CDeGiorgiSubsolutionNormalized d * A.1.Λ ^ ((d : ℝ) / 4) := by
        rw [CDeGiorgiSubsolutionNormalized]
        exact C_DeGiorgiSmallness_mul_right (d := d)
          (K_DeGiorgi_subsolution_normalized_pos (d := d)).le A.1.Λ_nonneg

/-- Normalized-coefficient De Giorgi `L∞` bound with the explicit scaling
`C(d) * Λ^(d/4)` on the unit ball. -/
theorem linfty_subsolution_DeGiorgi_normalized
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ}
    (hsub : IsSubsolution A.1 u)
    (hposInt :
      IntegrableOn (fun x => |max (u x) 0| ^ 2)
        (Metric.ball (0 : E) 1) volume) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))),
      max (u x) 0 ≤
        CDeGiorgiSubsolutionNormalized d *
          A.1.Λ ^ ((d : ℝ) / 4) *
          Real.sqrt (∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ 2 ∂volume) := by
  let I₀ : ℝ := ∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ 2 ∂volume
  have hsqrt_nonneg : 0 ≤ Real.sqrt I₀ := Real.sqrt_nonneg I₀
  have hconst :
      CDeGiorgiSubsolution d A.1 * Real.sqrt I₀ ≤
        CDeGiorgiSubsolutionNormalized d *
          A.1.Λ ^ ((d : ℝ) / 4) * Real.sqrt I₀ :=
    mul_le_mul_of_nonneg_right
      (C_DeGiorgi_subsolution_le_normalized (d := d) A) hsqrt_nonneg
  filter_upwards [linfty_subsolution_DeGiorgi (d := d) hd A.1 hsub hposInt] with x hx
  exact le_trans hx hconst

end LinftyAssembly

end DeGiorgi
