/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Probability.ExpectationMaximization
public import ReasLib.Analysis.Convex.MulLog

/-!
# Discrete EM likelihood monotonicity

For a fixed observation and reference posterior, an increase in the Q-function implies
a nondecrease in the observed-data log-likelihood under the posterior support condition.
-/

public section

open scoped BigOperators

namespace DiscreteEM

universe u v w

/- The real-valued posterior weights sum to `1`. The normalized joint ratios sum to
`1` in `ENNReal`, and the finite sum converts termwise because each weight is finite. -/
#check (_root_.DiscreteEM.sum_posteriorPmf_toReal_eq_one :
  ∀ {Theta : Type u} {X : Type v} {Y : Type w}
    [Fintype X] (joint : Theta → PMF (X × Y)) (theta : Theta) (y : Y)
    (hy : observedPmf joint theta y ≠ 0),
    (∑ x, (posteriorPmf joint theta y hy x).toReal) = 1)

/- Positive reference posterior weight forces positive candidate posterior weight
under the EM support condition. Positive real reference weight gives nonzero reference
mass, so the candidate joint mass and its normalized posterior mass are nonzero.
The candidate posterior mass is finite, so its real value is positive. -/
#check (_root_.DiscreteEM.posteriorPmf_toReal_pos_of_reference_pos :
  ∀ {Theta : Type u} {X : Type v} {Y : Type w}
    [Fintype X] (joint : Theta → PMF (X × Y)) (theta thetaV : Theta) (y : Y)
    (hy : observedPmf joint theta y ≠ 0) (hV : observedPmf joint thetaV y ≠ 0)
    (hSupport : ∀ x, posteriorPmf joint thetaV y hV x ≠ 0 → joint theta (x, y) ≠ 0)
    {x : X},
    0 < (posteriorPmf joint thetaV y hV x).toReal →
      0 < (posteriorPmf joint theta y hy x).toReal)

/- The scalar log-gap dominates the mass gap. At zero reference weight the mass
gap is nonpositive. For positive weights, the inequality for `x * log x` at
`x = a / b` rescales to the two-weight bound. -/
#check (_root_.Real.sub_le_mul_log_sub_log :
  ∀ {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a → 0 < b),
    a * (Real.log a - Real.log b) ≥ a - b)

/-- For nonnegative weights `a` and `b`, if positivity of `a` implies positivity of
`b`, the weighted log-gap dominates the mass gap. -/
lemma weightedLogDiff_ge_massDiff {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a → 0 < b) :
    a * (Real.log a - Real.log b) ≥ a - b := by
  exact _root_.Real.sub_le_mul_log_sub_log ha hb hab

/- The entropy correction term in the discrete EM decomposition is maximized at
the reference parameter `thetaV`. The two corrections average posterior logs
against the same reference weights. Summing the pointwise scalar log bounds gives
a nonnegative difference between the reference and candidate corrections because
both posterior families have total mass `1`. -/
#check (_root_.DiscreteEM.hFunction_le_self :
  ∀ {Theta : Type u} {X : Type v} {Y : Type w}
    [Fintype X] (joint : Theta → PMF (X × Y)) (theta thetaV : Theta) (y : Y)
    (hy : observedPmf joint theta y ≠ 0) (hV : observedPmf joint thetaV y ≠ 0)
    (hSupport : ∀ x, posteriorPmf joint thetaV y hV x ≠ 0 → joint theta (x, y) ≠ 0),
    hFunction joint theta thetaV y hy hV ≤ hFunction joint thetaV thetaV y hV hV)

/- vogel | Chap04.Prop_4_37 | ComputationalMethodsInverseProblems_Vogel_2002.Chap04.Prop_4_37
Proposition 4.37. If the discrete EM auxiliary function `qFunction` at a candidate
parameter `theta` is at least its value at the current iterate `thetaV`, then the
observed-data log-likelihood `observedLogLikelihood` does not decrease. -/
#check (_root_.DiscreteEM.observedLogLikelihood_ge_of_qFunction_ge :
  ∀ {Theta : Type u} {X : Type v} {Y : Type w}
    [Fintype X] (joint : Theta → PMF (X × Y)) (theta thetaV : Theta) (y : Y)
    (hV : observedPmf joint thetaV y ≠ 0)
    (hSupport : ∀ x, posteriorPmf joint thetaV y hV x ≠ 0 → joint theta (x, y) ≠ 0)
    (hQ : qFunction joint theta thetaV y hV ≥ qFunction joint thetaV thetaV y hV),
    observedLogLikelihood joint theta y ≥ observedLogLikelihood joint thetaV y)

end DiscreteEM
