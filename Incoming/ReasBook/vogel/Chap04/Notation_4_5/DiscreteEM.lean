/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Probability.ExpectationMaximization.Likelihood

/-!
# Discrete EM notation

The observed marginal sums joint masses over the hidden states as in (4.48).
For nonzero observed mass, the posterior is the normalized joint mass as
in (4.47). Its real weights sum to one, as recorded by
`DiscreteEM.sum_posteriorPmf_toReal_eq_one` in the full EM module.
-/

open DiscreteEM
open scoped BigOperators

universe u v w

#check (_root_.DiscreteEM.observedPmf :
  ∀ {Theta : Type u} {X : Type v} {Y : Type w}
    (joint : Theta → PMF (X × Y)) (theta : Theta),
    PMF Y)

#check (_root_.DiscreteEM.observedPmf_apply_eq_sum :
  ∀ {Theta : Type u} {X : Type v} {Y : Type w}
    [Fintype X] (joint : Theta → PMF (X × Y)) (theta : Theta) (y : Y),
    observedPmf joint theta y = ∑ x, joint theta (x, y))

#check (_root_.DiscreteEM.observedPmf_ne_zero_of_joint_ne_zero :
  ∀ {Theta : Type u} {X : Type v} {Y : Type w}
    (joint : Theta → PMF (X × Y)) (theta : Theta) (x : X) (y : Y)
    (hxy : joint theta (x, y) ≠ 0),
    observedPmf joint theta y ≠ 0)

#check (_root_.DiscreteEM.posteriorPmf_mass_eq_one :
  ∀ {Theta : Type u} {X : Type v} {Y : Type w}
    [Fintype X] (joint : Theta → PMF (X × Y)) (theta : Theta) (y : Y)
    (hy : observedPmf joint theta y ≠ 0),
    ∑ x, joint theta (x, y) / observedPmf joint theta y = 1)

#check (_root_.DiscreteEM.posteriorPmf :
  ∀ {Theta : Type u} {X : Type v} {Y : Type w}
    [Fintype X] (joint : Theta → PMF (X × Y)) (theta : Theta) (y : Y)
    (hy : observedPmf joint theta y ≠ 0),
    PMF X)

#check (_root_.DiscreteEM.posteriorPmf_apply :
  ∀ {Theta : Type u} {X : Type v} {Y : Type w}
    [Fintype X] (joint : Theta → PMF (X × Y)) (theta : Theta) (y : Y)
    (hy : observedPmf joint theta y ≠ 0) (x : X),
    posteriorPmf joint theta y hy x = joint theta (x, y) / observedPmf joint theta y)

#check (_root_.DiscreteEM.observedLogLikelihood :
  ∀ {Theta : Type u} {X : Type v} {Y : Type w}
    (joint : Theta → PMF (X × Y)) (theta : Theta) (y : Y),
    ℝ)

#check (_root_.DiscreteEM.observedLogLikelihood_def :
  ∀ {Theta : Type u} {X : Type v} {Y : Type w}
    (joint : Theta → PMF (X × Y)) (theta : Theta) (y : Y),
    observedLogLikelihood joint theta y = Real.log ((observedPmf joint theta y).toReal))

#check (_root_.DiscreteEM.completeLogLikelihood :
  ∀ {Theta : Type u} {X : Type v} {Y : Type w}
    (joint : Theta → PMF (X × Y)) (theta : Theta) (x : X) (y : Y),
    ℝ)

#check (_root_.DiscreteEM.completeLogLikelihood_def :
  ∀ {Theta : Type u} {X : Type v} {Y : Type w}
    (joint : Theta → PMF (X × Y)) (theta : Theta) (x : X) (y : Y),
    completeLogLikelihood joint theta x y = Real.log ((joint theta (x, y)).toReal))

#check (_root_.DiscreteEM.conditionalLogLikelihood :
  ∀ {Theta : Type u} {X : Type v} {Y : Type w}
    [Fintype X] (joint : Theta → PMF (X × Y)) (theta : Theta) (y : Y)
    (hy : observedPmf joint theta y ≠ 0) (x : X),
    ℝ)

#check (_root_.DiscreteEM.conditionalLogLikelihood_def :
  ∀ {Theta : Type u} {X : Type v} {Y : Type w}
    [Fintype X] (joint : Theta → PMF (X × Y)) (theta : Theta) (y : Y)
    (hy : observedPmf joint theta y ≠ 0) (x : X),
    conditionalLogLikelihood joint theta y hy x =
      Real.log ((posteriorPmf joint theta y hy x).toReal))

#check (_root_.DiscreteEM.conditionalLogLikelihood_congr_nonvanishing :
  ∀ {Theta : Type u} {X : Type v} {Y : Type w}
    [Fintype X] (joint : Theta → PMF (X × Y)) (theta : Theta) (y : Y)
    {hy hy' : observedPmf joint theta y ≠ 0} (x : X),
    conditionalLogLikelihood joint theta y hy x =
      conditionalLogLikelihood joint theta y hy' x)

#check (_root_.DiscreteEM.qFunction :
  ∀ {Theta : Type u} {X : Type v} {Y : Type w}
    [Fintype X] (joint : Theta → PMF (X × Y)) (theta thetaV : Theta) (y : Y)
    (hV : observedPmf joint thetaV y ≠ 0),
    ℝ)

#check (_root_.DiscreteEM.qFunction_def :
  ∀ {Theta : Type u} {X : Type v} {Y : Type w}
    [Fintype X] (joint : Theta → PMF (X × Y)) (theta thetaV : Theta) (y : Y)
    (hV : observedPmf joint thetaV y ≠ 0),
    qFunction joint theta thetaV y hV =
      ∑ x,
        (posteriorPmf joint thetaV y hV x).toReal * completeLogLikelihood joint theta x y)

#check (_root_.DiscreteEM.hFunction :
  ∀ {Theta : Type u} {X : Type v} {Y : Type w}
    [Fintype X] (joint : Theta → PMF (X × Y)) (theta thetaV : Theta) (y : Y)
    (hy : observedPmf joint theta y ≠ 0) (hV : observedPmf joint thetaV y ≠ 0),
    ℝ)

#check (_root_.DiscreteEM.hFunction_def :
  ∀ {Theta : Type u} {X : Type v} {Y : Type w}
    [Fintype X] (joint : Theta → PMF (X × Y)) (theta thetaV : Theta) (y : Y)
    (hy : observedPmf joint theta y ≠ 0) (hV : observedPmf joint thetaV y ≠ 0),
    hFunction joint theta thetaV y hy hV =
      ∑ x, (posteriorPmf joint thetaV y hV x).toReal *
        conditionalLogLikelihood joint theta y hy x)

#check (_root_.DiscreteEM.hFunction_congr_nonvanishing :
  ∀ {Theta : Type u} {X : Type v} {Y : Type w}
    [Fintype X] (joint : Theta → PMF (X × Y)) (theta thetaV : Theta) (y : Y)
    {hy hy' : observedPmf joint theta y ≠ 0} (hV : observedPmf joint thetaV y ≠ 0),
    hFunction joint theta thetaV y hy hV = hFunction joint theta thetaV y hy' hV)

#check (_root_.DiscreteEM.observedPmf_ne_zero_of_posterior_support :
  ∀ {Theta : Type u} {X : Type v} {Y : Type w}
    [Fintype X] (joint : Theta → PMF (X × Y)) (theta thetaV : Theta) (y : Y)
    (hV : observedPmf joint thetaV y ≠ 0)
    (hSupport : ∀ x, posteriorPmf joint thetaV y hV x ≠ 0 → joint theta (x, y) ≠ 0),
    observedPmf joint theta y ≠ 0)

#check (_root_.DiscreteEM.observedLogLikelihood_eq_complete_sub_conditional :
  ∀ {Theta : Type u} {X : Type v} {Y : Type w}
    [Fintype X] (joint : Theta → PMF (X × Y)) (theta : Theta) (y : Y)
    (x : X) (hxy : joint theta (x, y) ≠ 0),
    observedLogLikelihood joint theta y =
      completeLogLikelihood joint theta x y -
        conditionalLogLikelihood joint theta y
          (observedPmf_ne_zero_of_joint_ne_zero joint theta x y hxy) x)

#check (_root_.DiscreteEM.observedLogLikelihood_eq_complete_sub_conditional_of_nonvanishing :
  ∀ {Theta : Type u} {X : Type v} {Y : Type w}
    [Fintype X] (joint : Theta → PMF (X × Y)) (theta : Theta) (y : Y)
    (hy : observedPmf joint theta y ≠ 0) (x : X) (hxy : joint theta (x, y) ≠ 0),
    observedLogLikelihood joint theta y =
      completeLogLikelihood joint theta x y - conditionalLogLikelihood joint theta y hy x)

/- vogel | Chap04.Notation_4_5 | ComputationalMethodsInverseProblems_Vogel_2002.Chap04.Notation_4_5.DiscreteEM

The observed log-likelihood is Q minus H when the candidate joint mass is
nonzero on the support of the reference posterior.
-/
#check (_root_.DiscreteEM.observedLogLikelihood_eq_qFunction_sub_hFunction :
  ∀ {Theta : Type u} {X : Type v} {Y : Type w}
    [Fintype X] (joint : Theta → PMF (X × Y)) (theta thetaV : Theta) (y : Y)
    (hV : observedPmf joint thetaV y ≠ 0)
    (hSupport : ∀ x, posteriorPmf joint thetaV y hV x ≠ 0 → joint theta (x, y) ≠ 0),
    observedLogLikelihood joint theta y =
      qFunction joint theta thetaV y hV -
        hFunction joint theta thetaV y
          (observedPmf_ne_zero_of_posterior_support joint theta thetaV y hV hSupport) hV)

#check (_root_.DiscreteEM.observedLogLikelihood_eq_qFunction_sub_hFunction_of_nonvanishing :
  ∀ {Theta : Type u} {X : Type v} {Y : Type w}
    [Fintype X] (joint : Theta → PMF (X × Y)) (theta thetaV : Theta) (y : Y)
    (hy : observedPmf joint theta y ≠ 0) (hV : observedPmf joint thetaV y ≠ 0)
    (hSupport : ∀ x, posteriorPmf joint thetaV y hV x ≠ 0 → joint theta (x, y) ≠ 0),
    observedLogLikelihood joint theta y =
      qFunction joint theta thetaV y hV - hFunction joint theta thetaV y hy hV)
