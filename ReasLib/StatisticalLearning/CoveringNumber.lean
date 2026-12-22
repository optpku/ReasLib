/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pairwise
import Mathlib.Data.Nat.WithBot
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Fintype.Option
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Normed.Lp.PiLp
import ReasLib.Analysis.Metric.ExternalCovering
import ReasLib.Analysis.InnerProductSpace.Euclidean.L1Ball
import ReasLib.Analysis.InnerProductSpace.Euclidean.Packing

/-!
# Covering bounds for Euclidean and coordinate ℓ₁ balls

Finite nets in the Euclidean metric give a volumetric bound for Euclidean balls
and a signed-coordinate sampling bound for coordinate ℓ₁ balls.
-/

open Set
open Metric hiding coveringNumber packingNumber
open scoped BigOperators
open Classical

/-!
## Covering Number Bound for Euclidean Balls

We prove the standard covering number bound: for the Euclidean ball B_2^d(R) of radius R
in d dimensions, the covering number satisfies:

  N(ε, B_2^d(R)) ≤ (1 + 2R/ε)^d

-/

section EuclideanBall

open MeasureTheory Finset

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The closed Euclidean ball of radius R centered at 0 in EuclideanSpace ℝ ι. -/
abbrev euclideanBall (R : ℝ) : Set (EuclideanSpace ℝ ι) := Metric.closedBall 0 R

omit [Nonempty ι] in
/-- The Euclidean ball is totally bounded (since it's compact in finite dimensions). -/
lemma euclideanBall_totallyBounded (R : ℝ) : TotallyBounded (euclideanBall R : Set (EuclideanSpace ℝ ι)) :=
  (ProperSpace.isCompact_closedBall 0 R).totallyBounded

omit [Nonempty ι] in
/-- The Euclidean ball is nonempty for non-negative radius. -/
lemma euclideanBall_nonempty {R : ℝ} (hR : 0 ≤ R) : (euclideanBall R : Set (EuclideanSpace ℝ ι)).Nonempty :=
  ⟨0, Metric.mem_closedBall_self hR⟩

/-- The constant factor in the volume of a unit ball. -/
noncomputable def euclideanBallVolumeConst (d : ℕ) : ℝ :=
  Real.pi.sqrt ^ d / Real.Gamma (d / 2 + 1)

/-- The unit Euclidean ball volume factor is positive in every dimension. -/
lemma euclideanBallVolumeConst_pos (d : ℕ) : 0 < euclideanBallVolumeConst d := by
  unfold euclideanBallVolumeConst
  apply div_pos
  · exact pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d
  · have h : (0 : ℝ) < (d : ℝ) / 2 + 1 := by positivity
    exact Real.Gamma_pos_of_pos h

/-- The volume of a closed ball with radius r equals r^d times the unit ball volume. -/
lemma volume_closedBall_eq_rpow (x : EuclideanSpace ℝ ι) (r : ℝ) (hr : 0 ≤ r) :
    MeasureTheory.volume (Metric.closedBall x r) =
    ENNReal.ofReal (r ^ Fintype.card ι * euclideanBallVolumeConst (Fintype.card ι)) := by
  rw [EuclideanSpace.volume_closedBall]
  have hr_pow : ENNReal.ofReal r ^ Fintype.card ι = ENNReal.ofReal (r ^ Fintype.card ι) := by
    induction Fintype.card ι with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, ih]
      rw [mul_comm (ENNReal.ofReal _) (ENNReal.ofReal r)]
      rw [← ENNReal.ofReal_mul hr]
      rw [mul_comm r (r ^ n)]
  rw [hr_pow]
  unfold euclideanBallVolumeConst
  rw [← ENNReal.ofReal_mul (pow_nonneg hr _)]

omit [Nonempty ι] in
/-- The covering number of the Euclidean ball B(0, R) satisfies N(ε, B(0,R)) ≤ (1 + 2R/ε)^d.
    The metric (2-norm) is implicitly determined by the type EuclideanSpace ℝ ι.
    This version casts the covering number to ℝ for a clean bound without ceilings. -/
theorem coveringNumber_euclideanBall_le [Nonempty ι] {R eps : ℝ} (hR : 0 ≤ R) (heps : 0 < eps) :
    ((coveringNumber eps (euclideanBall R : Set (EuclideanSpace ℝ ι))).untop
        (ne_top_of_lt (coveringNumber_lt_top_of_totallyBounded heps
          (euclideanBall_totallyBounded R))) : ℝ) ≤
    (1 + 2 * R / eps) ^ Fintype.card ι := by
  obtain ⟨t, _, hcover, hcard⟩ :=
    Metric.exists_finset_cover_card_le_of_subset_closedBall hR heps
      (show (euclideanBall R : Set (EuclideanSpace ℝ ι)) ⊆ Metric.closedBall 0 R from
        Subset.rfl)
  have hnet : IsENet t eps (euclideanBall R) := by
    intro x hx
    obtain ⟨y, hy, hdist⟩ := hcover x hx
    exact mem_iUnion₂.mpr ⟨y, hy, Metric.mem_closedBall.mpr hdist⟩
  have hle := coveringNumber_le_card hnet
  have hfin := ne_top_of_lt (coveringNumber_lt_top_of_totallyBounded heps
    (euclideanBall_totallyBounded (ι := ι) R))
  have hnat : (coveringNumber eps (euclideanBall R : Set (EuclideanSpace ℝ ι))).untop hfin ≤
      t.card := by
    exact WithTop.coe_le_coe.mp ((WithTop.coe_untop _ hfin).le.trans hle)
  rw [finrank_euclideanSpace] at hcard
  exact (Nat.cast_le.mpr hnat).trans hcard

end EuclideanBall

/-!
## Covering Number Bound for the L1 Ball in Euclidean Space

We show the standard bound

  N(ε, B₁^d(R), ‖·‖₂) ≤ (2d+1)^{⌈R^2/ε^2⌉₊}.
-/

section L1Ball

open Finset BigOperators Real MeasureTheory ProbabilityTheory

variable {d : ℕ}

/-- The optional coordinate alphabet carries the discrete σ-algebra. -/
instance instMeasurableSpaceOptionFin (d : ℕ) : MeasurableSpace (Option (Fin d)) := ⊤
/-- Every singleton of the optional coordinate alphabet is measurable. -/
instance instMeasurableSingletonClassOptionFin (d : ℕ) : MeasurableSingletonClass (Option (Fin d)) :=
  ⟨fun _ => trivial⟩

-- deterministic sign (+1 for nonnegative, -1 for negative)
private noncomputable def sgn (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

private lemma abs_mul_sgn (x : ℝ) : |x| * sgn x = x := by
  by_cases hx : 0 ≤ x
  · simp [sgn, hx, abs_of_nonneg hx]
  · have hx' : x < 0 := lt_of_not_ge hx
    simp [sgn, hx, abs_of_neg hx']

private lemma sgn_sq (x : ℝ) : sgn x ^ 2 = 1 := by
  by_cases hx : 0 ≤ x <;> simp [sgn, hx]

/-- Decode `none` as zero and coordinate `j` as the vector supported at `j` with
coefficient `R` times the sign of `θ j`, using sign `+1` at zero. -/
noncomputable def vecθ (θ : EuclideanSpace ℝ (Fin d)) (R : ℝ) : Option (Fin d) → EuclideanSpace ℝ (Fin d)
  | none => 0
  | some j => EuclideanSpace.single j (R * sgn (θ j))

-- base sign for the net
private def sgnBool (b : Bool) : ℝ := if b then 1 else -1

private noncomputable def vec (R : ℝ) : Option (Fin d × Bool) → EuclideanSpace ℝ (Fin d)
  | none => 0
  | some (j, b) => EuclideanSpace.single j (R * sgnBool b)

private noncomputable def embed (θ : EuclideanSpace ℝ (Fin d)) : Option (Fin d) → Option (Fin d × Bool)
  | none => none
  | some j => some (j, decide (0 ≤ θ j))

private lemma sgnBool_decide (x : ℝ) : sgnBool (decide (0 ≤ x)) = sgn x := by
  by_cases hx : 0 ≤ x <;> simp [sgnBool, sgn, hx]

private lemma vec_embed (θ : EuclideanSpace ℝ (Fin d)) (R : ℝ) (o : Option (Fin d)) :
    vec R (embed θ o) = vecθ θ R o := by
  cases o <;> simp [embed, vec, vecθ, sgnBool_decide]

private noncomputable def avg (R : ℝ) (k : ℕ) (f : Fin k → Option (Fin d × Bool)) :
    EuclideanSpace ℝ (Fin d) :=
  (1 / (k : ℝ)) • ∑ i, vec R (f i)

/-- The normalized sum of the vectors decoded from a word of `k` optional coordinates. -/
noncomputable def avgθ (θ : EuclideanSpace ℝ (Fin d)) (R : ℝ) (k : ℕ) (f : Fin k → Option (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (1 / (k : ℝ)) • ∑ i, vecθ θ R (f i)

private lemma avg_embed (θ : EuclideanSpace ℝ (Fin d)) (R : ℝ) (k : ℕ) (f : Fin k → Option (Fin d)) :
    avg R k (fun i => embed θ (f i)) = avgθ θ R k f := by
  simp [avg, avgθ, vec_embed]

/-- The finite image of all length-`k` words under averaging over zero and the
signed coordinate vectors with coefficient magnitude `|R|`. -/
noncomputable def l1Net (R : ℝ) (k : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact (Finset.univ.image (avg R k))

/-- The signed-coordinate averages number at most `(2 * d + 1) ^ k`, the number of
length-`k` words in the sampling alphabet used to enumerate the net. -/
lemma l1Net_card_le (R : ℝ) (k : ℕ) :
    (l1Net (d := d) R k).card ≤ (2 * d + 1) ^ k := by
  classical
  have hle : (l1Net (d := d) R k).card ≤
      (Finset.univ : Finset (Fin k → Option (Fin d × Bool))).card := by
    simpa [l1Net] using (Finset.card_image_le : (Finset.univ.image (avg R k)).card ≤ _)
  have hcardS : Fintype.card (Option (Fin d × Bool)) = 2 * d + 1 := by
    simp [Fintype.card_option, Fintype.card_prod, Fintype.card_bool,
      Nat.mul_comm, Nat.add_comm]
  -- card univ for function space
  have hcard_univ :
      (Finset.univ : Finset (Fin k → Option (Fin d × Bool))).card = (2 * d + 1) ^ k := by
    -- card_univ = card_fun
    simp [hcardS]
  simpa [hcard_univ] using hle

/-- For `l1norm θ ≤ R`, assign mass `‖θ j‖ / R` to coordinate `j` and the remaining
mass to `none`. At `R = 0` the law is concentrated at `none`. -/
noncomputable def l1pmf (θ : EuclideanSpace ℝ (Fin d)) (R : ℝ) (hθ : l1norm θ ≤ R) :
    PMF (Option (Fin d)) := by
  classical
  refine PMF.ofFintype (fun o : Option (Fin d) => ?_) ?_
  · cases o with
    | none => exact ENNReal.ofReal (1 - l1norm θ / R)
    | some j => exact ENNReal.ofReal (‖θ j‖ / R)
  · -- sum to 1
    -- split option sum
    have hl1nonneg : 0 ≤ l1norm θ := Finset.sum_nonneg (fun i _ => norm_nonneg (θ i))
    have hR : 0 ≤ R := le_trans hl1nonneg hθ
    have hpos : 0 ≤ l1norm θ / R := by
      by_cases hR0 : R = 0
      · simp [hR0]
      · have hRpos : 0 < R := lt_of_le_of_ne hR (fun h => hR0 h.symm)
        exact div_nonneg hl1nonneg (le_of_lt hRpos)
    have hle : l1norm θ / R ≤ 1 := by
      by_cases hR0 : R = 0
      · simp [hR0]
      · have hRpos : 0 < R := lt_of_le_of_ne hR (fun h => hR0 h.symm)
        exact (div_le_one hRpos).2 hθ
    have hnonneg : 0 ≤ 1 - l1norm θ / R := by linarith
    -- evaluate sum over Option using Fintype.sum_option
    rw [Fintype.sum_option]
    by_cases hR0 : R = 0
    · -- R = 0 case: l1norm θ = 0 so θ = 0
      have hl1zero : l1norm θ = 0 := by
        have : l1norm θ ≤ 0 := by simp only [hR0] at hθ; exact hθ
        linarith
      have hcoord_zero : ∀ j : Fin d, ‖θ j‖ = 0 := by
        intro j
        have hsum : ∑ i, ‖θ i‖ = 0 := hl1zero
        exact Finset.sum_eq_zero_iff_of_nonneg (fun i _ => norm_nonneg _) |>.1 hsum j (by simp)
      simp only [hR0, div_zero, ENNReal.ofReal_zero, Finset.sum_const_zero, add_zero,
        sub_zero, ENNReal.ofReal_one]
    · -- R > 0 case
      have hRpos : 0 < R := lt_of_le_of_ne hR (fun h => hR0 h.symm)
      -- Convert to real calculation
      have hsum_real : (1 - l1norm θ / R) + ∑ j, ‖θ j‖ / R = 1 := by
        have : ∑ j : Fin d, ‖θ j‖ / R = l1norm θ / R := by
          simp only [l1norm, Finset.sum_div]
        rw [this]
        ring
      -- Use ENNReal.ofReal properties
      have hcoord_le : ∀ j : Fin d, ‖θ j‖ / R ≤ 1 := fun j => by
        have hjle : ‖θ j‖ ≤ l1norm θ := by
          simp only [l1norm]
          exact Finset.single_le_sum (fun i _ => norm_nonneg _) (Finset.mem_univ j)
        exact (div_le_one hRpos).2 (le_trans hjle hθ)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => div_nonneg (norm_nonneg _) (le_of_lt hRpos))]
      rw [← ENNReal.ofReal_add hnonneg (Finset.sum_nonneg (fun j _ =>
        div_nonneg (norm_nonneg _) (le_of_lt hRpos)))]
      rw [hsum_real, ENNReal.ofReal_one] 

/-- At positive radius, the signed-coordinate law has mean `θ j` in coordinate `j`. -/
lemma l1pmf_mean_coord (θ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    (hθ : l1norm θ ≤ R) (j : Fin d) :
    ∫ o, (vecθ θ R o) j ∂(l1pmf θ R hθ).toMeasure = θ j := by
  classical
  -- integral as finite sum using PMF.integral_eq_sum
  rw [PMF.integral_eq_sum]
  -- Split sum over Option using Fintype.sum_option
  rw [Fintype.sum_option]
  -- The none term contributes 0
  simp only [vecθ, WithLp.ofLp_zero, Pi.zero_apply, smul_zero, zero_add]
  -- For EuclideanSpace, use single_apply and collapse the sum
  simp only [PiLp.single_apply, smul_ite, smul_zero]
  rw [Finset.sum_ite_eq Finset.univ j (fun x => _ • (R * sgn (θ x)))]
  simp only [Finset.mem_univ, ite_true]
  -- Now simplify the PMF value and sign
  simp only [l1pmf, PMF.ofFintype_apply]
  have hnorm_nonneg : 0 ≤ ‖θ j‖ := norm_nonneg _
  have hpos : 0 ≤ ‖θ j‖ / R := div_nonneg hnorm_nonneg (le_of_lt hR)
  rw [ENNReal.toReal_ofReal hpos]
  -- Use sgn and norm relationship: |θ j| / R * (R * sgn(θ j)) = |θ j| * sgn(θ j) = θ j
  rw [Real.norm_eq_abs, smul_eq_mul]
  have hRne : R ≠ 0 := ne_of_gt hR
  field_simp
  rw [abs_mul_sgn] 

/-- At positive radius, the second moment in coordinate `j` is `R * ‖θ j‖`. -/
lemma l1pmf_second_moment_coord (θ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    (hθ : l1norm θ ≤ R) (j : Fin d) :
    ∫ o, ((vecθ θ R o) j) ^ 2 ∂(l1pmf θ R hθ).toMeasure = R * ‖θ j‖ := by
  classical
  -- compute by finite sum, only the j term contributes
  rw [PMF.integral_eq_sum]
  rw [Fintype.sum_option]
  -- The none term contributes 0^2 = 0
  simp only [vecθ, WithLp.ofLp_zero, Pi.zero_apply, sq]
  -- Handle EuclideanSpace.single_apply
  simp only [PiLp.single_apply, ite_mul, mul_ite, mul_zero, zero_mul, smul_ite, smul_zero]
  -- Simplify nested if with same condition
  have hsum_simp : ∀ x, (if j = x then (if j = x then ((l1pmf θ R hθ) (some x)).toReal •
      (R * sgn (θ x) * (R * sgn (θ x))) else 0) else 0) =
      (if j = x then ((l1pmf θ R hθ) (some x)).toReal • (R * sgn (θ x) * (R * sgn (θ x))) else 0) := by
    intro x; split_ifs <;> rfl
  simp only [hsum_simp]
  rw [Finset.sum_ite_eq Finset.univ j (fun x => _ • ((R * sgn (θ x)) * (R * sgn (θ x))))]
  simp only [Finset.mem_univ, ite_true]
  -- Simplify (R * sgn(θ j))^2 = R^2
  have hsgn_sq : (R * sgn (θ j)) * (R * sgn (θ j)) = R ^ 2 := by
    rw [← sq, mul_pow, sgn_sq, mul_one]
  rw [hsgn_sq]
  -- Simplify PMF value
  simp only [l1pmf, PMF.ofFintype_apply]
  have hnorm_nonneg : 0 ≤ ‖θ j‖ := norm_nonneg _
  have hpos : 0 ≤ ‖θ j‖ / R := div_nonneg hnorm_nonneg (le_of_lt hR)
  rw [ENNReal.toReal_ofReal hpos]
  rw [Real.norm_eq_abs, smul_eq_mul]
  field_simp
  ring

/-- If `θ` lies in the ℓ₁-ball of positive radius `R`, a word of `k` samples has an
average within Euclidean distance `eps` of `θ` when `eps > 0` and `R² ≤ k · eps²`. -/
lemma exists_avgθ_close (θ : EuclideanSpace ℝ (Fin d)) {R eps : ℝ} (hR : 0 < R)
    (hε : 0 < eps) (hθ : l1norm θ ≤ R) (k : ℕ) (hk : R ^ 2 ≤ (k : ℝ) * eps ^ 2) :
    ∃ f : Fin k → Option (Fin d), dist (avgθ θ R k f) θ ≤ eps := by
  classical
  -- build product measure of k independent samples
  let p := l1pmf θ R hθ
  let μ : Measure (Option (Fin d)) := p.toMeasure
  let ν : Measure (Fin k → Option (Fin d)) := Measure.pi (fun _ : Fin k => μ)
  have hprob : IsProbabilityMeasure ν := by
    infer_instance

  -- expected squared distance bound
  have hbound :
      ∫ ω, dist (avgθ θ R k ω) θ ^ 2 ∂ν ≤ R ^ 2 / (k : ℝ) := by
    -- Express dist² as sum of coordinate squared differences
    have hdist_eq : ∀ ω, dist (avgθ θ R k ω) θ ^ 2 =
        ∑ j, ((avgθ θ R k ω).ofLp j - θ.ofLp j) ^ 2 := by
      intro ω
      rw [PiLp.dist_sq_eq_of_L2]
      congr 1
      ext j
      rw [Real.dist_eq, sq_abs]
    simp_rw [hdist_eq]
    -- Push integral inside sum (finite sum)
    rw [MeasureTheory.integral_finsetSum Finset.univ]
    swap
    · intro j _
      exact Integrable.of_finite
    -- Now bound each coordinate's contribution
    -- The goal is: ∑ j, ∫ ω, ((avgθ θ R k ω).ofLp j - θ.ofLp j) ^ 2 ∂ν ≤ R² / k
    have hcoord_bound : ∀ j : Fin d,
        ∫ ω, ((avgθ θ R k ω).ofLp j - θ.ofLp j) ^ 2 ∂ν ≤ R * ‖θ j‖ / k := by
      intro j
      -- The average at coordinate j: (avgθ θ R k ω).ofLp j = (1/k) * ∑ᵢ (vecθ θ R (ω i)).ofLp j
      have havg_coord : ∀ ω, (avgθ θ R k ω).ofLp j = (k : ℝ)⁻¹ * ∑ i, (vecθ θ R (ω i)).ofLp j := by
        intro ω
        simp only [avgθ, one_div, PiLp.smul_apply, smul_eq_mul]
        congr 1
        simp only [WithLp.ofLp_sum, Finset.sum_apply]
      calc ∫ ω, ((avgθ θ R k ω).ofLp j - θ.ofLp j) ^ 2 ∂ν
          ≤ ∫ ω, ((avgθ θ R k ω).ofLp j - θ.ofLp j) ^ 2 ∂ν := le_refl _
        _ ≤ R * ‖θ j‖ / k := by
            -- Use that for product measure, the variance of sum equals sum of variances
            -- and bound each variance by R * |θ_j| / k
            by_cases hk0 : k = 0
            · -- k = 0 is impossible since R² ≤ k * ε² and R > 0
              exfalso
              simp only [hk0, Nat.cast_zero, zero_mul] at hk
              have : 0 < R ^ 2 := sq_pos_of_pos hR
              linarith
            · have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
              have h2mom := l1pmf_second_moment_coord θ hR hθ j
              have hmean := l1pmf_mean_coord θ hR hθ j
              have hsingle_var : ∫ o, ((vecθ θ R o).ofLp j - θ.ofLp j)^2 ∂μ ≤ R * ‖θ j‖ := by
                -- E[(X - θ_j)²] = E[X²] - 2θ_j·E[X] + θ_j² = E[X²] - θ_j²
                -- = R*|θ_j| - θ_j² ≤ R*|θ_j| (since θ_j² ≥ 0)
                have hexp_sq : ∫ o, ((vecθ θ R o).ofLp j)^2 ∂μ = R * ‖θ j‖ := h2mom
                have hexp : ∫ o, (vecθ θ R o).ofLp j ∂μ = θ.ofLp j := hmean
                -- Use E[(X-μ)²] = E[X²] - μ²
                have hvariance : ∫ o, ((vecθ θ R o).ofLp j - θ.ofLp j)^2 ∂μ =
                    ∫ o, ((vecθ θ R o).ofLp j)^2 ∂μ - (θ.ofLp j)^2 := by
                  calc ∫ o, ((vecθ θ R o).ofLp j - θ.ofLp j)^2 ∂μ
                      = ∫ o, ((vecθ θ R o).ofLp j)^2 - 2 * θ.ofLp j * (vecθ θ R o).ofLp j +
                          (θ.ofLp j)^2 ∂μ := by
                        congr 1; ext o; ring
                    _ = ∫ o, ((vecθ θ R o).ofLp j)^2 ∂μ -
                        2 * θ.ofLp j * ∫ o, (vecθ θ R o).ofLp j ∂μ +
                        ∫ o, (θ.ofLp j)^2 ∂μ := by
                        rw [MeasureTheory.integral_add]
                        rw [MeasureTheory.integral_sub]
                        rw [MeasureTheory.integral_const_mul]
                        all_goals exact Integrable.of_finite
                    _ = ∫ o, ((vecθ θ R o).ofLp j)^2 ∂μ -
                        2 * θ.ofLp j * θ.ofLp j + (θ.ofLp j)^2 := by
                        rw [hexp]
                        rw [MeasureTheory.integral_const]
                        -- μ = PMF.toMeasure, which is a probability measure
                        have hμprob : MeasureTheory.IsProbabilityMeasure μ := by
                          simp only [μ]
                          infer_instance
                        simp only [smul_eq_mul]
                        -- μ.real Set.univ = (μ Set.univ).toReal = 1.toReal = 1
                        have huniv : μ.real Set.univ = 1 := by
                          unfold Measure.real
                          rw [hμprob.measure_univ]
                          rfl
                        rw [huniv, one_mul]
                    _ = ∫ o, ((vecθ θ R o).ofLp j)^2 ∂μ - (θ.ofLp j)^2 := by ring
                rw [hvariance, hexp_sq]
                have hsq_nonneg : 0 ≤ (θ.ofLp j)^2 := sq_nonneg _
                linarith
              calc ∫ ω, ((avgθ θ R k ω).ofLp j - θ.ofLp j) ^ 2 ∂ν
                  ≤ (k : ℝ)⁻¹ * (∫ o, ((vecθ θ R o).ofLp j - θ.ofLp j)^2 ∂μ) := by
                    -- Define centered random variable
                    let Y := fun i (ω : Fin k → Option (Fin d)) => (vecθ θ R (ω i)).ofLp j - θ.ofLp j
                    have havg_Y : ∀ ω, (avgθ θ R k ω).ofLp j - θ.ofLp j = (↑k)⁻¹ * ∑ i, Y i ω := by
                      intro ω
                      rw [havg_coord]
                      simp only [Y]
                      have hsum_eq : ∑ x : Fin k, ((vecθ θ R (ω x)).ofLp j - θ.ofLp j) =
                          ∑ x : Fin k, (vecθ θ R (ω x)).ofLp j - ∑ _x : Fin k, θ.ofLp j := by
                        rw [Finset.sum_sub_distrib]
                      rw [hsum_eq]
                      have hconst : ∑ _x : Fin k, θ.ofLp j = k * θ.ofLp j := by
                        simp only [Finset.sum_const, Finset.card_fin]
                        rw [nsmul_eq_mul]
                      rw [hconst]
                      have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
                      field_simp
                    simp_rw [havg_Y]
                    have hsq_factor : ∀ ω, ((↑k)⁻¹ * ∑ i, Y i ω) ^ 2 = (↑k)⁻¹ ^ 2 * (∑ i, Y i ω) ^ 2 := by intro ω; ring
                    simp_rw [hsq_factor]
                    rw [integral_const_mul]
                    have hexpand_sq : ∀ ω, (∑ i, Y i ω) ^ 2 = ∑ i, ∑ l, Y i ω * Y l ω := by intro ω; rw [sq, Finset.sum_mul_sum]
                    simp_rw [hexpand_sq]
                    rw [integral_finsetSum]; swap; · intro i _; exact Integrable.of_finite
                    simp_rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
                    -- Establish independence of Y_i under ν using iIndepFun_pi
                    have hindep : ProbabilityTheory.iIndepFun (fun i (ω : Fin k → Option (Fin d)) => Y i ω) ν := by
                      simp only [Y]
                      have hμprob : ∀ _ : Fin k, IsProbabilityMeasure μ := fun _ => by simp only [μ]; infer_instance
                      -- First establish that coordinate projections are iIndepFun
                      let f : (i : Fin k) → Option (Fin d) → Option (Fin d) := fun _ => id
                      have hf_meas : ∀ i, AEMeasurable (f i) μ := fun _ => measurable_id.aemeasurable
                      have hid := @ProbabilityTheory.iIndepFun_pi (Fin k) _ (fun _ => Option (Fin d)) _
                        (fun _ => μ) hμprob (fun _ => Option (Fin d)) _ f hf_meas
                      simp only [f, id_eq] at hid
                      -- Now compose with the centering function
                      let g : (i : Fin k) → Option (Fin d) → ℝ := fun _ o => (vecθ θ R o).ofLp j - θ.ofLp j
                      have hg_meas : ∀ i, Measurable (g i) := fun _ => measurable_of_countable _
                      have hcomp := hid.comp g hg_meas
                      simp only [g] at hcomp
                      exact hcomp
                    -- Show each Y_i has mean 0
                    have hY_mean_zero : ∀ i, ∫ ω, Y i ω ∂ν = 0 := by
                      intro i; simp only [Y]
                      have hmeas : AEStronglyMeasurable (fun o : Option (Fin d) => (vecθ θ R o).ofLp j - θ.ofLp j) μ := by
                        exact Measurable.aestronglyMeasurable (measurable_of_countable _)
                      have heq := MeasureTheory.integral_comp_eval (μ := fun _ : Fin k => μ) (i := i) hmeas
                      simp only [μ, ν] at heq ⊢; rw [heq, integral_sub (Integrable.of_finite) (Integrable.of_finite), hmean, integral_const]
                      have hμprob : IsProbabilityMeasure ((l1pmf θ R hθ).toMeasure) := by infer_instance
                      unfold Measure.real
                      rw [hμprob.measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, sub_self]
                    -- Cross terms (i ≠ l) vanish due to independence and zero mean
                    have hcross : ∀ i l, i ≠ l → ∫ ω, Y i ω * Y l ω ∂ν = 0 := by
                      intro i l hil; have hpair := hindep.indepFun hil
                      have hmeas_i : AEStronglyMeasurable (Y i) ν := Measurable.aestronglyMeasurable (measurable_of_countable _)
                      have hmeas_l : AEStronglyMeasurable (Y l) ν := Measurable.aestronglyMeasurable (measurable_of_countable _)
                      rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hpair hmeas_i hmeas_l, hY_mean_zero i, hY_mean_zero l, mul_zero]
                    -- Diagonal terms equal single-sample variance
                    have hdiag : ∀ i, ∫ ω, Y i ω * Y i ω ∂ν = ∫ o, ((vecθ θ R o).ofLp j - θ.ofLp j)^2 ∂μ := by
                      intro i; simp only [Y]
                      have hmeas : AEStronglyMeasurable (fun o : Option (Fin d) => ((vecθ θ R o).ofLp j - θ.ofLp j)^2) μ := by
                        exact Measurable.aestronglyMeasurable (measurable_of_countable _)
                      have heq := MeasureTheory.integral_comp_eval (μ := fun _ : Fin k => μ) (i := i) hmeas
                      simp only [μ, ν] at heq ⊢; convert heq using 2; ext ω; ring
                    -- Simplify sum: only diagonal terms survive
                    have hsum_eq : ∑ i : Fin k, ∑ l : Fin k, ∫ ω, Y i ω * Y l ω ∂ν = ∑ i : Fin k, ∫ o, ((vecθ θ R o).ofLp j - θ.ofLp j)^2 ∂μ := by
                      congr 1; ext i
                      rw [Finset.sum_eq_single (a := i)]
                      · exact hdiag i
                      · intro l _ hli; exact hcross i l (Ne.symm hli)
                      · intro hi; exact (hi (Finset.mem_univ i)).elim
                    rw [hsum_eq, Finset.sum_const, Finset.card_fin]
                    -- Now k⁻² * (k * ∫ ...) = k⁻¹ * ∫ ...
                    have halg : ((↑k)⁻¹ : ℝ) ^ 2 * (↑k * ∫ o, ((vecθ θ R o).ofLp j - θ.ofLp j)^2 ∂μ) =
                                (↑k)⁻¹ * ∫ o, ((vecθ θ R o).ofLp j - θ.ofLp j)^2 ∂μ := by
                      have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
                      field_simp
                    rw [nsmul_eq_mul, halg]
                _ ≤ (k : ℝ)⁻¹ * (R * ‖θ j‖) := by
                    apply mul_le_mul_of_nonneg_left hsingle_var (inv_nonneg.mpr (le_of_lt hkpos))
                _ = R * ‖θ j‖ / k := by rw [mul_comm, div_eq_mul_inv]
    -- Sum the coordinate bounds
    calc ∑ j, ∫ ω, ((avgθ θ R k ω).ofLp j - θ.ofLp j) ^ 2 ∂ν
        ≤ ∑ j, R * ‖θ j‖ / k := Finset.sum_le_sum (fun j _ => hcoord_bound j)
      _ = R / k * ∑ j, ‖θ j‖ := by rw [← Finset.sum_div, ← Finset.mul_sum]; ring
      _ = R / k * l1norm θ := by rfl
      _ ≤ R / k * R := by
          apply mul_le_mul_of_nonneg_left hθ
          by_cases hk0 : k = 0
          · simp [hk0]
          · exact div_nonneg (le_of_lt hR) (Nat.cast_nonneg k)
      _ = R ^ 2 / k := by ring
  -- apply first moment method
  have hint : Integrable (fun ω => dist (avgθ θ R k ω) θ ^ 2) ν := by
    -- finite space integrability
    have : Finite (Fin k → Option (Fin d)) := by
      infer_instance
    exact (Integrable.of_finite (μ := ν))
  obtain ⟨f, hf⟩ :=
    (MeasureTheory.exists_le_integral (μ := ν)
      (f := fun ω => dist (avgθ θ R k ω) θ ^ 2) hint)
  -- compare to eps^2
  have hk' : R ^ 2 / (k : ℝ) ≤ eps ^ 2 := by
    -- from hk
    have hk_rearranged : R ^ 2 ≤ eps ^ 2 * (k : ℝ) := by
      rw [mul_comm]; exact hk
    have hkpos : 0 < (k : ℝ) := by
      by_cases hk0 : k = 0
      · -- if k=0, then hk implies R=0, contradiction with hR
        exfalso
        have hR2 : R ^ 2 ≤ 0 := by
          have : R ^ 2 ≤ (k : ℝ) * eps ^ 2 := hk
          simp only [hk0, Nat.cast_zero, zero_mul] at this
          exact this
        have hRpos2 : 0 < R ^ 2 := sq_pos_of_pos hR
        linarith
      · exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
    exact (div_le_iff₀ hkpos).2 hk_rearranged
  have hdist : dist (avgθ θ R k f) θ ^ 2 ≤ eps ^ 2 := by
    exact le_trans hf (le_trans hbound hk')
  have hdist' : dist (avgθ θ R k f) θ ≤ eps := by
    -- take square root
    have hnonneg : 0 ≤ dist (avgθ θ R k f) θ := dist_nonneg
    have hnonneg' : 0 ≤ eps := le_of_lt hε
    exact (sq_le_sq₀ hnonneg hnonneg').1 hdist
  exact ⟨f, hdist'⟩

/-- The coordinate ℓ₁-ball of nonnegative radius `R` has external Euclidean covering
number at positive radius `eps` at most `(2 * d + 1) ^ ⌈R² / eps²⌉₊`. -/
theorem coveringNumber_l1Ball_le {R eps : ℝ} (hR : 0 ≤ R) (hε : 0 < eps) :
    coveringNumber eps (l1Ball (d := d) R) ≤ (2 * d + 1) ^ (⌈R ^ 2 / eps ^ 2⌉₊) := by
  classical
  -- handle R = 0 separately
  by_cases hR0 : R = 0
  · subst hR0
    -- l1Ball 0 = {0}
    have hnet : IsENet ({0} : Finset (EuclideanSpace ℝ (Fin d))) eps (l1Ball (d := d) 0) := by
      intro x hx
      have hxeq0 : x = 0 := by
        have hle : l1norm x ≤ 0 := hx
        have hnonneg : 0 ≤ l1norm x := Finset.sum_nonneg (fun i _ => norm_nonneg _)
        have hl1zero : l1norm x = 0 := le_antisymm hle hnonneg
        -- if l1norm x = 0, then x=0
        ext i
        have hcoord : ‖x i‖ = 0 := by
          have hsum : ∑ j, ‖x j‖ = 0 := hl1zero
          exact Finset.sum_eq_zero_iff_of_nonneg (fun j _ => norm_nonneg _) |>.1 hsum i (by simp)
        exact norm_eq_zero.1 hcoord
      subst hxeq0
      exact Set.mem_iUnion₂.mpr ⟨0, by simp, Metric.mem_closedBall_self (by linarith)⟩
    simpa using (coveringNumber_le_card hnet)
  · have hRpos : 0 < R := lt_of_le_of_ne hR (fun h => hR0 h.symm)
    set k : ℕ := ⌈R ^ 2 / eps ^ 2⌉₊ with hk
    -- build the net
    let N : Finset (EuclideanSpace ℝ (Fin d)) := l1Net (d := d) R k
    have hcard : (N.card : WithTop ℕ) ≤ (2 * d + 1) ^ k := by
      exact_mod_cast (l1Net_card_le (d := d) R k)
    -- show N is an eps-net
    have hnet : IsENet N eps (l1Ball (d := d) R) := by
      intro θ hθ
      -- choose f with avg close
      have hk' : R ^ 2 ≤ (k : ℝ) * eps ^ 2 := by
        -- from k = ceil
        have := Nat.le_ceil (R ^ 2 / eps ^ 2)
        -- rearrange
        have hk' : (R ^ 2 / eps ^ 2) ≤ k := by
          simpa [hk] using this
        have hk'' : R ^ 2 ≤ (k : ℝ) * eps ^ 2 := by
          have hε2 : 0 < eps ^ 2 := by nlinarith
          have := (div_le_iff₀ hε2).1 hk'
          simpa [mul_comm, mul_left_comm, mul_assoc] using this
        exact hk''
      obtain ⟨f, hf⟩ := exists_avgθ_close (θ := θ) (R := R) (eps := eps) hRpos hε hθ k hk'
      -- map to N using embed
      let g : Fin k → Option (Fin d × Bool) := fun i => embed θ (f i)
      have hmem : avg R k g ∈ N := by
        -- by definition of N
        have : avg R k g ∈ Finset.univ.image (avg R k) := by
          exact Finset.mem_image.mpr ⟨g, Finset.mem_univ g, rfl⟩
        simp only [N, l1Net, this]
      -- conclude
      have hdist : dist θ (avg R k g) ≤ eps := by
        -- use avg_embed and dist_comm
        have heq : avg R k g = avgθ θ R k f := avg_embed θ R k f
        rw [heq, dist_comm]
        exact hf
      exact Set.mem_iUnion₂.mpr ⟨_, hmem, Metric.mem_closedBall.mpr hdist⟩
    -- finish with coveringNumber_le_card
    exact (coveringNumber_le_card hnet).trans hcard

end L1Ball
