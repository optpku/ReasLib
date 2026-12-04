/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.Extr
public import ReasLib.Probability.JointPMF
import ReasLib.Analysis.Convex.MulLog
import Mathlib.Tactic.Ring

/-!
# Discrete expectation maximization

A parameterized joint probability mass function determines the observed
marginal and, for observations of positive mass, the posterior law of the
hidden variable. On a finite hidden space, the observed log-likelihood
decomposes into the posterior average of the complete-data log-likelihood
(the Q-function) minus the posterior average of the conditional
log-likelihood. Both averages use the posterior at the current parameter.

An EM update globally maximizes the Q-function and a trajectory repeats
these updates from a specified start. When the candidate has positive
joint mass on the support of the current posterior, increasing the
Q-function can only increase or preserve the observed log-likelihood.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 4.
-/

public section

noncomputable section

open scoped BigOperators

namespace DiscreteEM

universe u v w

variable {Theta : Type u} {X : Type v} {Y : Type w}

/-- The observed marginal PMF `p_Y(·; θ)` obtained from the joint law `joint θ`. -/
@[expose]
def observedPmf (joint : Theta → PMF (X × Y)) (theta : Theta) : PMF Y :=
  ProbabilityTheory.JointPmf.sndMarginal (joint theta)

/-- The observed mass at `y` is the sum of the joint masses over the finite hidden space. -/
theorem observedPmf_apply_eq_sum
    [Fintype X] (joint : Theta → PMF (X × Y)) (theta : Theta) (y : Y) :
    observedPmf joint theta y = ∑ x, joint theta (x, y) := by
  simpa only [observedPmf, tsum_fintype] using
    ProbabilityTheory.JointPmf.sndMarginal_apply (joint theta) y

/-- Nonzero joint mass at `(x, y)` forces nonzero observed mass at `y`. -/
theorem observedPmf_ne_zero_of_joint_ne_zero
    (joint : Theta → PMF (X × Y)) (theta : Theta) (x : X) (y : Y)
    (hxy : joint theta (x, y) ≠ 0) :
    observedPmf joint theta y ≠ 0 := by
  have hySupport : y ∈ (observedPmf joint theta).support := by
    rw [observedPmf, ProbabilityTheory.JointPmf.sndMarginal, PMF.mem_support_map_iff]
    exact ⟨(x, y), ((joint theta).mem_support_iff (x, y)).2 hxy, rfl⟩
  exact ((observedPmf joint theta).mem_support_iff y).1 hySupport

/-- The ratio `joint θ (x, y) / observedPmf joint θ y` has total mass `1` when
`observedPmf joint θ y ≠ 0`. -/
theorem posteriorPmf_mass_eq_one
    [Fintype X] (joint : Theta → PMF (X × Y)) (theta : Theta) (y : Y)
    (hy : observedPmf joint theta y ≠ 0) :
    ∑ x, joint theta (x, y) / observedPmf joint theta y = 1 := by
  -- Factor out the constant denominator and rewrite the numerator as the observed marginal.
  calc
    ∑ x, joint theta (x, y) / observedPmf joint theta y =
        ∑ x, joint theta (x, y) * (observedPmf joint theta y)⁻¹ := by
      simp [div_eq_mul_inv]
    _ = (∑ x, joint theta (x, y)) * (observedPmf joint theta y)⁻¹ := by
      rw [Finset.sum_mul]
    _ = observedPmf joint theta y * (observedPmf joint theta y)⁻¹ := by
      rw [observedPmf_apply_eq_sum]
    _ = observedPmf joint theta y / observedPmf joint theta y := by
      rw [div_eq_mul_inv]
    _ = 1 := by
      exact ENNReal.div_self hy (PMF.apply_ne_top (observedPmf joint theta) y)

/-- The conditional hidden-state PMF `p_{X | Y}(· | y; θ)` for a finite hidden space
and a nonzero observed marginal at `y`. -/
@[expose]
def posteriorPmf
    [Fintype X] (joint : Theta → PMF (X × Y)) (theta : Theta) (y : Y)
    (hy : observedPmf joint theta y ≠ 0) : PMF X :=
  PMF.ofFintype
    (fun x ↦ joint theta (x, y) / observedPmf joint theta y)
    (posteriorPmf_mass_eq_one joint theta y hy)

/-- The posterior mass at `x` is the joint mass at `(x, y)` divided by the observed mass at `y`. -/
theorem posteriorPmf_apply
    [Fintype X] (joint : Theta → PMF (X × Y)) (theta : Theta) (y : Y)
    (hy : observedPmf joint theta y ≠ 0) (x : X) :
    posteriorPmf joint theta y hy x = joint theta (x, y) / observedPmf joint theta y := by
  rfl

/-- The real-valued posterior weights over the finite hidden space sum to `1`. -/
theorem sum_posteriorPmf_toReal_eq_one
    [Fintype X] (joint : Theta → PMF (X × Y)) (theta : Theta) (y : Y)
    (hy : observedPmf joint theta y ≠ 0) :
    ∑ x, (posteriorPmf joint theta y hy x).toReal = 1 := by
  have hMass : ∑ x, posteriorPmf joint theta y hy x = 1 := by
    simpa [posteriorPmf_apply] using posteriorPmf_mass_eq_one joint theta y hy
  -- Convert the finite `ENNReal` normalization of the posterior into a real-valued one.
  calc
    ∑ x, (posteriorPmf joint theta y hy x).toReal =
        ENNReal.toReal (∑ x, posteriorPmf joint theta y hy x) := by
      symm
      exact ENNReal.toReal_sum fun x _ => PMF.apply_ne_top (posteriorPmf joint theta y hy) x
    _ = 1 := by rw [hMass, ENNReal.toReal_one]

/-- The observed-data log-likelihood `log (observedPmf joint θ y)`. -/
@[expose]
def observedLogLikelihood (joint : Theta → PMF (X × Y)) (theta : Theta) (y : Y) : ℝ :=
  Real.log ((observedPmf joint theta y).toReal)

/-- The observed-data log-likelihood is the real logarithm of the observed marginal mass. -/
theorem observedLogLikelihood_def
    (joint : Theta → PMF (X × Y)) (theta : Theta) (y : Y) :
    observedLogLikelihood joint theta y = Real.log ((observedPmf joint theta y).toReal) := by
  rfl

/-- The complete-data log-likelihood `log (joint θ (x, y))`. -/
@[expose]
def completeLogLikelihood
    (joint : Theta → PMF (X × Y)) (theta : Theta) (x : X) (y : Y) : ℝ :=
  Real.log ((joint theta (x, y)).toReal)

/-- The complete-data log-likelihood is the real logarithm of the joint mass of the pair. -/
theorem completeLogLikelihood_def
    (joint : Theta → PMF (X × Y)) (theta : Theta) (x : X) (y : Y) :
    completeLogLikelihood joint theta x y = Real.log ((joint theta (x, y)).toReal) := by
  rfl

/-- The conditional log-likelihood `log (posteriorPmf joint θ y hy x)`. -/
@[expose]
def conditionalLogLikelihood
    [Fintype X] (joint : Theta → PMF (X × Y)) (theta : Theta) (y : Y)
    (hy : observedPmf joint theta y ≠ 0) (x : X) : ℝ :=
  Real.log ((posteriorPmf joint theta y hy x).toReal)

/-- The conditional log-likelihood is the real logarithm of the posterior mass at `x`. -/
theorem conditionalLogLikelihood_def
    [Fintype X] (joint : Theta → PMF (X × Y)) (theta : Theta) (y : Y)
    (hy : observedPmf joint theta y ≠ 0) (x : X) :
    conditionalLogLikelihood joint theta y hy x =
      Real.log ((posteriorPmf joint theta y hy x).toReal) := by
  rfl

/-- `conditionalLogLikelihood` is independent of the chosen proof that
`observedPmf joint θ y ≠ 0`. -/
theorem conditionalLogLikelihood_congr_nonvanishing
    [Fintype X] (joint : Theta → PMF (X × Y)) (theta : Theta) (y : Y)
    {hy hy' : observedPmf joint theta y ≠ 0} (x : X) :
    conditionalLogLikelihood joint theta y hy x =
      conditionalLogLikelihood joint theta y hy' x := by
  simp [conditionalLogLikelihood, posteriorPmf_apply]

/-- The E-step functional `Q(θ | y; θ_v)` obtained by averaging the complete-data
log-likelihood against the posterior at `thetaV`. -/
@[expose]
def qFunction
    [Fintype X] (joint : Theta → PMF (X × Y)) (theta thetaV : Theta) (y : Y)
    (hV : observedPmf joint thetaV y ≠ 0) : ℝ :=
  ∑ x, (posteriorPmf joint thetaV y hV x).toReal * completeLogLikelihood joint theta x y

/-- The E-step functional sums the candidate complete-data log-likelihood weighted by the
reference posterior over the finite hidden space. -/
theorem qFunction_def
    [Fintype X] (joint : Theta → PMF (X × Y)) (theta thetaV : Theta) (y : Y)
    (hV : observedPmf joint thetaV y ≠ 0) :
    qFunction joint theta thetaV y hV =
      ∑ x,
        (posteriorPmf joint thetaV y hV x).toReal * completeLogLikelihood joint theta x y := by
  rfl

/-- The entropy-style correction term `H(θ | y; θ_v)` obtained by averaging the
conditional log-likelihood at `theta` against the posterior at `thetaV`. -/
@[expose]
def hFunction
    [Fintype X] (joint : Theta → PMF (X × Y)) (theta thetaV : Theta) (y : Y)
    (hy : observedPmf joint theta y ≠ 0) (hV : observedPmf joint thetaV y ≠ 0) : ℝ :=
  ∑ x, (posteriorPmf joint thetaV y hV x).toReal * conditionalLogLikelihood joint theta y hy x

/-- The entropy correction sums the candidate conditional log-likelihood weighted by the
reference posterior over the finite hidden space. -/
theorem hFunction_def
    [Fintype X] (joint : Theta → PMF (X × Y)) (theta thetaV : Theta) (y : Y)
    (hy : observedPmf joint theta y ≠ 0) (hV : observedPmf joint thetaV y ≠ 0) :
    hFunction joint theta thetaV y hy hV =
      ∑ x, (posteriorPmf joint thetaV y hV x).toReal *
        conditionalLogLikelihood joint theta y hy x := by
  rfl

/-- `hFunction` is independent of the chosen proof that
`observedPmf joint θ y ≠ 0`. -/
theorem hFunction_congr_nonvanishing
    [Fintype X] (joint : Theta → PMF (X × Y)) (theta thetaV : Theta) (y : Y)
    {hy hy' : observedPmf joint theta y ≠ 0} (hV : observedPmf joint thetaV y ≠ 0) :
    hFunction joint theta thetaV y hy hV = hFunction joint theta thetaV y hy' hV := by
  simp [hFunction, conditionalLogLikelihood, posteriorPmf_apply]

/-- The candidate observed mass at `y` is nonzero if every hidden state with nonzero
reference posterior mass has nonzero candidate joint mass at `(x, y)`. -/
theorem observedPmf_ne_zero_of_posterior_support
    [Fintype X] (joint : Theta → PMF (X × Y)) (theta thetaV : Theta) (y : Y)
    (hV : observedPmf joint thetaV y ≠ 0)
    (hSupport : ∀ x, posteriorPmf joint thetaV y hV x ≠ 0 → joint theta (x, y) ≠ 0) :
    observedPmf joint theta y ≠ 0 := by
  obtain ⟨x, hx⟩ := (posteriorPmf joint thetaV y hV).support_nonempty
  exact observedPmf_ne_zero_of_joint_ne_zero joint theta x y <|
    hSupport x (((posteriorPmf joint thetaV y hV).mem_support_iff x).1 hx)

/-- The pointwise identity `l_Y = l_(X,Y) - l_(X|Y)` on pairs `(x, y)` where
`joint θ (x, y) ≠ 0`. -/
theorem observedLogLikelihood_eq_complete_sub_conditional
    [Fintype X] (joint : Theta → PMF (X × Y)) (theta : Theta) (y : Y)
    (x : X) (hxy : joint theta (x, y) ≠ 0) :
    observedLogLikelihood joint theta y =
      completeLogLikelihood joint theta x y -
        conditionalLogLikelihood joint theta y
          (observedPmf_ne_zero_of_joint_ne_zero joint theta x y hxy) x := by
  let hy : observedPmf joint theta y ≠ 0 :=
    observedPmf_ne_zero_of_joint_ne_zero joint theta x y hxy
  have hxyReal : (joint theta (x, y)).toReal ≠ 0 := by
    exact ENNReal.toReal_ne_zero.2 ⟨hxy, PMF.apply_ne_top (joint theta) (x, y)⟩
  have hyReal : (observedPmf joint theta y).toReal ≠ 0 := by
    exact ENNReal.toReal_ne_zero.2 ⟨hy, PMF.apply_ne_top (observedPmf joint theta) y⟩
  -- Rewrite the conditional term using the posterior ratio, then apply `log_div`.
  rw [observedLogLikelihood_def, completeLogLikelihood_def, conditionalLogLikelihood_def]
  rw [posteriorPmf_apply, ENNReal.toReal_div, Real.log_div hxyReal hyReal]
  ring

/-- At a pair with nonzero joint mass, the observed log-likelihood equals the complete
log-likelihood minus the conditional log-likelihood for any proof of marginal nonvanishing. -/
theorem observedLogLikelihood_eq_complete_sub_conditional_of_nonvanishing
    [Fintype X] (joint : Theta → PMF (X × Y)) (theta : Theta) (y : Y)
    (hy : observedPmf joint theta y ≠ 0) (x : X) (hxy : joint theta (x, y) ≠ 0) :
    observedLogLikelihood joint theta y =
      completeLogLikelihood joint theta x y - conditionalLogLikelihood joint theta y hy x := by
  have hcond :
      conditionalLogLikelihood joint theta y
        (observedPmf_ne_zero_of_joint_ne_zero joint theta x y hxy) x =
        conditionalLogLikelihood joint theta y hy x := by
    simp [conditionalLogLikelihood, posteriorPmf_apply]
  calc
    observedLogLikelihood joint theta y =
        completeLogLikelihood joint theta x y -
          conditionalLogLikelihood joint theta y
            (observedPmf_ne_zero_of_joint_ne_zero joint theta x y hxy) x :=
      observedLogLikelihood_eq_complete_sub_conditional joint theta y x hxy
    _ = completeLogLikelihood joint theta x y - conditionalLogLikelihood joint theta y hy x := by
      rw [hcond]

/-- The EM decomposition
`observedLogLikelihood joint θ y = qFunction joint θ θ_v y hV - hFunction joint θ θ_v y hy hV`
under the support condition that every hidden state with positive posterior weight at `thetaV`
also has positive joint mass at `theta`. -/
theorem observedLogLikelihood_eq_qFunction_sub_hFunction
    [Fintype X] (joint : Theta → PMF (X × Y)) (theta thetaV : Theta) (y : Y)
    (hV : observedPmf joint thetaV y ≠ 0)
    (hSupport : ∀ x, posteriorPmf joint thetaV y hV x ≠ 0 → joint theta (x, y) ≠ 0) :
    observedLogLikelihood joint theta y =
      qFunction joint theta thetaV y hV -
        hFunction joint theta thetaV y
          (observedPmf_ne_zero_of_posterior_support joint theta thetaV y hV hSupport) hV := by
  let hy : observedPmf joint theta y ≠ 0 :=
    observedPmf_ne_zero_of_posterior_support joint theta thetaV y hV hSupport
  have weightedPointwise :
      ∀ x,
        (posteriorPmf joint thetaV y hV x).toReal * observedLogLikelihood joint theta y =
          (posteriorPmf joint thetaV y hV x).toReal *
              completeLogLikelihood joint theta x y -
            (posteriorPmf joint thetaV y hV x).toReal *
              conditionalLogLikelihood joint theta y hy x := by
    intro x
    by_cases hx : posteriorPmf joint thetaV y hV x = 0
    · -- Off posterior support, the weight is zero and the identity is trivial.
      simp [hx]
    · -- On posterior support, use the pointwise likelihood decomposition and
      -- then distribute the weight.
      have hxy : joint theta (x, y) ≠ 0 := hSupport x hx
      calc
        (posteriorPmf joint thetaV y hV x).toReal * observedLogLikelihood joint theta y =
            (posteriorPmf joint thetaV y hV x).toReal *
              (completeLogLikelihood joint theta x y -
                conditionalLogLikelihood joint theta y hy x) := by
          rw [
            observedLogLikelihood_eq_complete_sub_conditional_of_nonvanishing
              joint theta y hy x hxy
          ]
        _ =
            (posteriorPmf joint thetaV y hV x).toReal *
                completeLogLikelihood joint theta x y -
              (posteriorPmf joint thetaV y hV x).toReal *
                conditionalLogLikelihood joint theta y hy x := by
          ring
  -- Normalize the posterior weights so the constant observed likelihood becomes a weighted sum.
  calc
    observedLogLikelihood joint theta y = 1 * observedLogLikelihood joint theta y := by ring
    _ =
        (∑ x, (posteriorPmf joint thetaV y hV x).toReal) *
          observedLogLikelihood joint theta y := by
      rw [sum_posteriorPmf_toReal_eq_one joint thetaV y hV]
    _ = ∑ x, (posteriorPmf joint thetaV y hV x).toReal * observedLogLikelihood joint theta y := by
      rw [Finset.sum_mul]
    _ =
        ∑ x,
          ((posteriorPmf joint thetaV y hV x).toReal *
                completeLogLikelihood joint theta x y -
              (posteriorPmf joint thetaV y hV x).toReal *
                conditionalLogLikelihood joint theta y hy x) := by
      refine Finset.sum_congr rfl ?_
      intro x hx
      exact weightedPointwise x
    _ =
        (∑ x,
            (posteriorPmf joint thetaV y hV x).toReal *
              completeLogLikelihood joint theta x y) -
          ∑ x,
            (posteriorPmf joint thetaV y hV x).toReal *
              conditionalLogLikelihood joint theta y hy x := by
      rw [Finset.sum_sub_distrib]
    _ = qFunction joint theta thetaV y hV - hFunction joint theta thetaV y hy hV := by
      rw [qFunction_def, hFunction_def]

/-- The observed log-likelihood equals the E-step functional minus the entropy correction
if every hidden state with nonzero reference posterior mass has nonzero candidate joint
mass. The entropy correction uses the supplied proof of candidate marginal nonvanishing. -/
theorem observedLogLikelihood_eq_qFunction_sub_hFunction_of_nonvanishing
    [Fintype X] (joint : Theta → PMF (X × Y)) (theta thetaV : Theta) (y : Y)
    (hy : observedPmf joint theta y ≠ 0) (hV : observedPmf joint thetaV y ≠ 0)
    (hSupport : ∀ x, posteriorPmf joint thetaV y hV x ≠ 0 → joint theta (x, y) ≠ 0) :
    observedLogLikelihood joint theta y =
      qFunction joint theta thetaV y hV - hFunction joint theta thetaV y hy hV := by
  have hH :
      hFunction joint theta thetaV y
        (observedPmf_ne_zero_of_posterior_support joint theta thetaV y hV hSupport) hV =
        hFunction joint theta thetaV y hy hV := by
    simp [hFunction, conditionalLogLikelihood, posteriorPmf_apply]
  calc
    observedLogLikelihood joint theta y =
        qFunction joint theta thetaV y hV -
          hFunction joint theta thetaV y
            (observedPmf_ne_zero_of_posterior_support joint theta thetaV y hV hSupport) hV :=
      observedLogLikelihood_eq_qFunction_sub_hFunction joint theta thetaV y hV hSupport
    _ = qFunction joint theta thetaV y hV - hFunction joint theta thetaV y hy hV := by
      rw [hH]

/-- Positive real reference posterior mass implies positive real candidate posterior mass
when the candidate joint mass is nonzero on the reference posterior support. -/
theorem posteriorPmf_toReal_pos_of_reference_pos
    [Fintype X] (joint : Theta → PMF (X × Y)) (theta thetaV : Theta) (y : Y)
    (hy : observedPmf joint theta y ≠ 0) (hV : observedPmf joint thetaV y ≠ 0)
    (hSupport : ∀ x, posteriorPmf joint thetaV y hV x ≠ 0 → joint theta (x, y) ≠ 0)
    {x : X} :
    0 < (posteriorPmf joint thetaV y hV x).toReal →
      0 < (posteriorPmf joint theta y hy x).toReal := by
  intro hx
  have href_ne_zero : posteriorPmf joint thetaV y hV x ≠ 0 := by
    -- A strictly positive real coercion comes from a nonzero posterior mass.
    intro hzero
    simp [hzero] at hx
  have hjoint_ne_zero : joint theta (x, y) ≠ 0 :=
    hSupport x href_ne_zero
  have hpost_ne_zero : posteriorPmf joint theta y hy x ≠ 0 := by
    -- The support hypothesis keeps the normalized candidate posterior nonzero.
    rw [posteriorPmf_apply]
    exact ENNReal.div_ne_zero.2 ⟨hjoint_ne_zero, PMF.apply_ne_top (observedPmf joint theta) y⟩
  -- Convert the nonzero `ENNReal` posterior mass back to positive real form.
  exact ENNReal.toReal_pos_iff.mpr
    ⟨pos_iff_ne_zero.mpr hpost_ne_zero, PMF.apply_lt_top (posteriorPmf joint theta y hy) x⟩

/-- With nonzero observed mass at both parameters and nonzero candidate joint mass on the
reference posterior support, the entropy correction at `theta` is at most its value
at `thetaV`. Both corrections use the reference posterior weights. -/
theorem hFunction_le_self
    [Fintype X] (joint : Theta → PMF (X × Y)) (theta thetaV : Theta) (y : Y)
    (hy : observedPmf joint theta y ≠ 0) (hV : observedPmf joint thetaV y ≠ 0)
    (hSupport : ∀ x, posteriorPmf joint thetaV y hV x ≠ 0 → joint theta (x, y) ≠ 0) :
    hFunction joint theta thetaV y hy hV ≤ hFunction joint thetaV thetaV y hV hV := by
  rw [hFunction_def, hFunction_def]
  simp_rw [conditionalLogLikelihood_def]
  refine Real.sum_mul_log_le_sum_mul_log_self
    (fun x ↦ (posteriorPmf joint thetaV y hV x).toReal)
    (fun x ↦ (posteriorPmf joint theta y hy x).toReal)
    (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg) ?_ ?_
  · rw [sum_posteriorPmf_toReal_eq_one joint thetaV y hV,
      sum_posteriorPmf_toReal_eq_one joint theta y hy]
  · intro x hx
    exact posteriorPmf_toReal_pos_of_reference_pos joint theta thetaV y hy hV hSupport hx

/-- If the reference observed mass at `y` is nonzero and candidate joint mass is nonzero on
the reference posterior support, an increase in `qFunction` from `thetaV` to `theta`
implies a nondecrease in the observed-data log-likelihood at `y`. -/
theorem observedLogLikelihood_ge_of_qFunction_ge
    [Fintype X] (joint : Theta → PMF (X × Y)) (theta thetaV : Theta) (y : Y)
    (hV : observedPmf joint thetaV y ≠ 0)
    (hSupport : ∀ x, posteriorPmf joint thetaV y hV x ≠ 0 → joint theta (x, y) ≠ 0)
    (hQ : qFunction joint theta thetaV y hV ≥ qFunction joint thetaV thetaV y hV) :
    observedLogLikelihood joint theta y ≥ observedLogLikelihood joint thetaV y := by
  have hy : observedPmf joint theta y ≠ 0 :=
    observedPmf_ne_zero_of_posterior_support joint theta thetaV y hV hSupport
  have hSelfSupport : ∀ x, posteriorPmf joint thetaV y hV x ≠ 0 → joint thetaV (x, y) ≠ 0 := by
    intro x hx hJoint
    exact hx <| by simp [posteriorPmf_apply, hJoint]
  calc
    observedLogLikelihood joint thetaV y
        = qFunction joint thetaV thetaV y hV - hFunction joint thetaV thetaV y hV hV := by
      exact observedLogLikelihood_eq_qFunction_sub_hFunction_of_nonvanishing
        joint thetaV thetaV y hV hV hSelfSupport
    _ ≤ qFunction joint theta thetaV y hV - hFunction joint thetaV thetaV y hV hV := by
      exact sub_le_sub_right hQ _
    _ ≤ qFunction joint theta thetaV y hV - hFunction joint theta thetaV y hy hV := by
      exact sub_le_sub_left (hFunction_le_self joint theta thetaV y hy hV hSupport) _
    _ = observedLogLikelihood joint theta y := by
      exact (observedLogLikelihood_eq_qFunction_sub_hFunction_of_nonvanishing
        joint theta thetaV y hy hV hSupport
      ).symm

/-- A one-step discrete EM update from `thetaV` to `thetaNext` for the observed datum
`y` consists of a nonvanishing observed mass at `thetaV` together with `thetaNext`
maximizing `qFunction` on `Set.univ`. -/
@[expose]
def IsUpdate
    [Fintype X] (joint : Theta → PMF (X × Y)) (y : Y) (thetaV thetaNext : Theta) : Prop :=
  ∃ hV : observedPmf joint thetaV y ≠ 0,
    IsMaxOn (fun theta ↦ qFunction joint theta thetaV y hV) Set.univ thetaNext

/-- An EM update holds exactly when the observed mass at `thetaV` is nonzero and
`thetaNext` globally maximizes the corresponding Q-function. -/
theorem isUpdate_iff
    [Fintype X] (joint : Theta → PMF (X × Y)) (y : Y) (thetaV thetaNext : Theta) :
    IsUpdate joint y thetaV thetaNext ↔
      ∃ hV : observedPmf joint thetaV y ≠ 0,
        IsMaxOn (fun theta ↦ qFunction joint theta thetaV y hV) Set.univ thetaNext := by
  -- This is just the definitional expansion of the packaged one-step update relation.
  rfl

/-- An EM sequence starts at the prescribed initial guess and every successive pair
of iterates satisfies the one-step EM update relation. -/
@[expose]
def IsTrajectory
    [Fintype X] (joint : Theta → PMF (X × Y)) (y : Y) (theta0 : Theta) (theta : ℕ → Theta) :
    Prop :=
  theta 0 = theta0 ∧ ∀ v, IsUpdate joint y (theta v) (theta (v + 1))

/-- An EM trajectory holds exactly when `theta` starts at `theta0` and satisfies the
one-step EM update relation at every natural-number index. -/
theorem isTrajectory_iff
    [Fintype X] (joint : Theta → PMF (X × Y)) (y : Y) (theta0 : Theta) (theta : ℕ → Theta) :
    IsTrajectory joint y theta0 theta ↔
      theta 0 = theta0 ∧ ∀ v, IsUpdate joint y (theta v) (theta (v + 1)) := by
  -- This is just the definitional expansion of the packaged EM sequence predicate.
  rfl

/-- An `IsTrajectory` witness records the prescribed initial guess at index `0`. -/
theorem IsTrajectory.initial
    [Fintype X] {joint : Theta → PMF (X × Y)} {y : Y} {theta0 : Theta} {theta : ℕ → Theta}
    (hseq : IsTrajectory joint y theta0 theta) :
    theta 0 = theta0 := by
  -- Normalize the sequence predicate once, then project the initial-value field.
  exact (isTrajectory_iff joint y theta0 theta).mp hseq |>.1

/-- An `IsTrajectory` witness records the one-step EM update relation at every index. -/
theorem IsTrajectory.step
    [Fintype X] {joint : Theta → PMF (X × Y)} {y : Y} {theta0 : Theta} {theta : ℕ → Theta}
    (hseq : IsTrajectory joint y theta0 theta) (v : ℕ) :
    IsUpdate joint y (theta v) (theta (v + 1)) := by
  -- Normalize the sequence predicate once, then project the recurrence field at `v`.
  exact (isTrajectory_iff joint y theta0 theta).mp hseq |>.2 v

/-- A one-step EM update exposes the M-step maximization clause for some witness
`hV : observedPmf joint thetaV y ≠ 0`. -/
theorem IsUpdate.isMaxOn
    [Fintype X] {joint : Theta → PMF (X × Y)} {y : Y} {thetaV thetaNext : Theta}
    (hstep : IsUpdate joint y thetaV thetaNext) :
    ∃ hV : observedPmf joint thetaV y ≠ 0,
      IsMaxOn (fun theta ↦ qFunction joint theta thetaV y hV) Set.univ thetaNext := by
  -- Normalize the step predicate once, then expose its existential witness unchanged.
  exact (isUpdate_iff joint y thetaV thetaNext).mp hstep

end DiscreteEM
