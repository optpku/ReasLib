/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import ReasLib.Analysis.Order.PositiveOrthant.Pi
public import ReasLib.Probability.Distributions.Poisson
public import ReasLib.Probability.Likelihood

import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Likelihood for a vector of Poisson counts

The likelihood is the product of the Poisson masses at the observed counts.
At positive rates, its negative logarithm is the sum of the terms
`λ i - d i * log (λ i)` plus a constant given by the log-factorials of the counts.
For positive counts the objective is strictly convex on the positive orthant
and has the observed count vector as its unique minimizer. That vector also
maximizes the likelihood over all nonnegative rate vectors, including when
some counts vanish.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 4.
-/

public section

noncomputable section

open MeasureTheory
open scoped BigOperators NNReal ProbabilityTheory

namespace PoissonLikelihood

universe u

/-- If every observed count is strictly positive, then the observed count vector lies in the
positive orthant. -/
theorem observedCountVector_mem_positiveOrthant
    {ι : Type u} (d : ι → ℕ) (hposd : ∀ i, 0 < d i) :
    (fun i ↦ (d i : ℝ)) ∈ positiveOrthant ι := by
  refine (mem_positiveOrthant_iff _).2 ?_
  intro i
  exact_mod_cast hposd i

variable {ι : Type u} [Fintype ι]

/-- The additive constant `∑ i, log ((d i)!)` in the Poisson negative log-likelihood. -/
@[expose]
def poissonNegLogLikelihoodConst (d : ι → ℕ) : ℝ :=
  ∑ i, Real.log ((Nat.factorial (d i)) : ℝ)

/-- The defining finite-sum formula for `poissonNegLogLikelihoodConst`. -/
theorem poissonNegLogLikelihoodConst_def (d : ι → ℕ) :
    poissonNegLogLikelihoodConst d = ∑ i, Real.log ((Nat.factorial (d i)) : ℝ) :=
  rfl

/-- The variable part `∑ i, (λ i - d i * log (λ i))` of the Poisson negative log-likelihood. -/
@[expose]
def poissonNegLogLikelihood (d : ι → ℕ) (lambda : ι → ℝ) : ℝ :=
  ∑ i, (lambda i - (d i : ℝ) * Real.log (lambda i))

/-- The defining finite-sum formula for `poissonNegLogLikelihood`. -/
theorem poissonNegLogLikelihood_def (d : ι → ℕ) (lambda : ι → ℝ) :
    poissonNegLogLikelihood d lambda =
      ∑ i, (lambda i - (d i : ℝ) * Real.log (lambda i)) :=
  rfl

/-- The singleton-mass likelihood of the finite Poisson vector model at counts `d` is
the product of the coordinate Poisson masses at the nonnegative rates `rate`. -/
theorem likelihood_poissonVector_eq (d : ι → ℕ) (rate : ι → ℝ≥0) :
    ProbabilityTheory.likelihood
        (fun rate x ↦ (ProbabilityTheory.poissonVector rate).real {x})
        (fun i ↦ (d i : ℝ))
        rate
      =
      ∏ i, Real.exp (-(rate i : ℝ)) * (rate i : ℝ) ^ d i / ((Nat.factorial (d i)) : ℝ) := by
  -- Unfold the likelihood and evaluate the product measure on the observed singleton.
  rw [ProbabilityTheory.likelihood_apply, MeasureTheory.measureReal_def,
    ProbabilityTheory.poissonVector_apply_singleton, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl ?_
  intro i _
  change Po(ℝ, rate i).real {(d i : ℝ)} =
    Real.exp (-(rate i : ℝ)) * (rate i : ℝ) ^ d i / ((Nat.factorial (d i)) : ℝ)
  rw [MeasureTheory.map_measureReal_apply
    (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)) (measurableSet_singleton _)]
  have hpreimage : Nat.cast ⁻¹' ({(d i : ℝ)} : Set ℝ) = ({d i} : Set ℕ) := by
    ext n
    simp
  rw [hpreimage]
  exact ProbabilityTheory.poissonMeasure_real_singleton (rate i) (d i)

/-- At a strictly positive rate, the log of a Poisson mass at count `k` splits into the negative
rate, `k` times the log rate, and the negative log factorial. -/
private lemma log_massFactor_eq {k : ℕ} {r : ℝ≥0} (hr : 0 < (r : ℝ)) :
    Real.log (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / ((Nat.factorial k : ℝ))) =
      -(r : ℝ) + (k : ℝ) * Real.log (r : ℝ) - Real.log ((Nat.factorial k : ℝ)) := by
  -- Split the logarithm of the Poisson factor into exponential, power, and factorial pieces.
  rw [Real.log_div (by positivity) (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k))]
  rw [Real.log_mul (Real.exp_pos _).ne' (pow_ne_zero _ hr.ne')]
  rw [Real.log_exp, Real.log_pow]

/-- For a positive weight `a`, the scalar Poisson objective `x ↦ x - a * log x` is strictly
convex on the positive ray. -/
private lemma strictConvexOn_coordinateObjective {a : ℝ} (ha : 0 < a) :
    StrictConvexOn ℝ (Set.Ioi 0) (fun x : ℝ ↦ x - a * Real.log x) := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro x hx y hy hxy α β hα hβ hαβ
  -- Strict concavity of `log` gives the only strict step; the affine part is exact.
  have hlog :
      α * Real.log x + β * Real.log y < Real.log (α * x + β * y) := by
    simpa [smul_eq_mul] using strictConcaveOn_log_Ioi.2 hx hy hxy hα hβ hαβ
  have hscaled :
      a * (α * Real.log x + β * Real.log y) < a * Real.log (α * x + β * y) :=
    mul_lt_mul_of_pos_left hlog ha
  calc
    (α * x + β * y) - a * Real.log (α * x + β * y) <
        (α * x + β * y) - a * (α * Real.log x + β * Real.log y) := by
      linarith
    _ = α * (x - a * Real.log x) + β * (y - a * Real.log y) := by
      ring

/-- For a nonnegative weight `a`, the scalar Poisson objective `x ↦ x - a * log x`
is convex on the positive ray. -/
lemma convexOn_coordinateObjective
    {a : ℝ} (ha : 0 ≤ a) :
    ConvexOn ℝ (Set.Ioi 0) (fun x : ℝ ↦ x - a * Real.log x) := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro x hx y hy α β hα hβ hαβ
  have hlog :
      α * Real.log x + β * Real.log y ≤ Real.log (α * x + β * y) := by
    simpa [smul_eq_mul] using
      strictConcaveOn_log_Ioi.concaveOn.2 hx hy hα hβ hαβ
  have hscaled :
      a * (α * Real.log x + β * Real.log y) ≤
        a * Real.log (α * x + β * y) :=
    mul_le_mul_of_nonneg_left hlog ha
  calc
    (α * x + β * y) - a * Real.log (α * x + β * y) ≤
        (α * x + β * y) - a * (α * Real.log x + β * Real.log y) := by
      linarith
    _ = α * (x - a * Real.log x) + β * (y - a * Real.log y) := by
      ring

/-- For a positive weight `a`, the scalar Poisson objective `b - a * log b` attains its
minimum over positive `b` at `b = a`. -/
lemma coordinateObjective_le_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a - a * Real.log a ≤ b - a * Real.log b := by
  -- Apply the standard bound `log t ≤ t - 1` to `t = b / a` and rearrange.
  have hscaled :
      a * Real.log (b / a) ≤ b - a := by
    calc
      a * Real.log (b / a) ≤ a * (b / a - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hb ha)) ha.le
      _ = b - a := by
        calc
          a * (b / a - 1) = a * (b / a) - a := by ring
          _ = a * (b * a⁻¹) - a := by rw [div_eq_mul_inv]
          _ = (a * a⁻¹) * b - a := by ring
          _ = b - a := by rw [mul_inv_cancel₀ ha.ne', one_mul]
  have hrearranged :
      a * Real.log b - a * Real.log a ≤ b - a := by
    simpa [Real.log_div hb.ne' ha.ne', mul_sub] using hscaled
  linarith

/-- When every observed count is positive, each coordinate contribution to the Poisson
negative log-likelihood at the observed counts is at most its value at any positive rate vector. -/
lemma coordinateObjective_le_at_observedCount
    {ι : Type u} (d : ι → ℕ) (hposd : ∀ i, 0 < d i) {lambda : ι → ℝ}
    (hlambda : lambda ∈ positiveOrthant ι) (i : ι) :
    (d i : ℝ) - (d i : ℝ) * Real.log (d i : ℝ) ≤
      lambda i - (d i : ℝ) * Real.log (lambda i) := by
  have hdi : 0 < (d i : ℝ) := by
    exact_mod_cast hposd i
  have hlambdai : 0 < lambda i :=
    (mem_positiveOrthant_iff lambda).1 hlambda i
  exact coordinateObjective_le_of_pos hdi hlambdai

/-- The scalar Poisson mass at count `k` is maximized at rate `k` over all nonnegative rates,
including zero. -/
private lemma massFactor_le_at_count (k : ℕ) (r : ℝ≥0) :
    Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / ((Nat.factorial k : ℝ)) ≤
      Real.exp (-(k : ℝ)) * (k : ℝ) ^ k / ((Nat.factorial k : ℝ)) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · -- When the observed count is zero, only the exponential term remains.
    have hrnonneg : 0 ≤ (r : ℝ) := by exact_mod_cast r.2
    have hexp : Real.exp (-(r : ℝ)) ≤ Real.exp 0 := by
      exact Real.exp_le_exp.mpr (by linarith)
    convert hexp using 1 <;> simp
  · have hk : 0 < k := Nat.pos_of_ne_zero hk0
    rcases eq_or_ne r 0 with rfl | hr0
    · -- For positive counts, the boundary rate `r = 0` makes the mass factor vanish.
      have hright :
          0 ≤ Real.exp (-(k : ℝ)) * (k : ℝ) ^ k / ((Nat.factorial k : ℝ)) := by
        positivity
      simpa [hk.ne'] using hright
    · have hkReal : 0 < (k : ℝ) := by exact_mod_cast hk
      have hr : 0 < (r : ℝ) := by
        exact_mod_cast (show 0 < r from pos_iff_ne_zero.mpr hr0)
      have hobjective :
          -(r : ℝ) + (k : ℝ) * Real.log (r : ℝ) ≤
            -(k : ℝ) + (k : ℝ) * Real.log (k : ℝ) := by
        have hmin := coordinateObjective_le_of_pos hkReal hr
        linarith
      have hprod :
          Real.exp (-(r : ℝ)) * (r : ℝ) ^ k ≤
            Real.exp (-(k : ℝ)) * (k : ℝ) ^ k := by
        have hexp :
            Real.exp (-(r : ℝ) + (k : ℝ) * Real.log (r : ℝ)) ≤
              Real.exp (-(k : ℝ) + (k : ℝ) * Real.log (k : ℝ)) :=
          Real.exp_le_exp.mpr hobjective
        have hleft :
            Real.exp (-(r : ℝ) + (k : ℝ) * Real.log (r : ℝ)) =
              Real.exp (-(r : ℝ)) * (r : ℝ) ^ k := by
          calc
            Real.exp (-(r : ℝ) + (k : ℝ) * Real.log (r : ℝ)) =
                Real.exp (-(r : ℝ)) * Real.exp ((k : ℝ) * Real.log (r : ℝ)) := by
              rw [Real.exp_add]
            _ = Real.exp (-(r : ℝ)) * Real.exp (Real.log ((r : ℝ) ^ (k : ℝ))) := by
              rw [← Real.log_rpow hr (k : ℝ)]
            _ = Real.exp (-(r : ℝ)) * ((r : ℝ) ^ (k : ℝ)) := by
              rw [Real.exp_log (by positivity)]
            _ = Real.exp (-(r : ℝ)) * (r : ℝ) ^ k := by
              rw [Real.rpow_natCast]
        have hright :
            Real.exp (-(k : ℝ) + (k : ℝ) * Real.log (k : ℝ)) =
              Real.exp (-(k : ℝ)) * (k : ℝ) ^ k := by
          calc
            Real.exp (-(k : ℝ) + (k : ℝ) * Real.log (k : ℝ)) =
                Real.exp (-(k : ℝ)) * Real.exp ((k : ℝ) * Real.log (k : ℝ)) := by
              rw [Real.exp_add]
            _ = Real.exp (-(k : ℝ)) * Real.exp (Real.log ((k : ℝ) ^ (k : ℝ))) := by
              rw [← Real.log_rpow hkReal (k : ℝ)]
            _ = Real.exp (-(k : ℝ)) * ((k : ℝ) ^ (k : ℝ)) := by
              rw [Real.exp_log (by positivity)]
            _ = Real.exp (-(k : ℝ)) * (k : ℝ) ^ k := by
              rw [Real.rpow_natCast]
        rw [hleft, hright] at hexp
        exact hexp
      simpa [div_eq_mul_inv] using
        mul_le_mul_of_nonneg_right hprod (by positivity : 0 ≤ ((Nat.factorial k : ℝ)⁻¹))

/-- At strictly positive rates, the negative log-likelihood of the finite Poisson vector at
counts `d` is the sum of the variable objective and the log-factorial constant. -/
theorem negLog_likelihood_eq (d : ι → ℕ) (rate : ι → ℝ≥0)
    (hpos : ∀ i, 0 < (rate i : ℝ)) :
    -Real.log
        (ProbabilityTheory.likelihood
          (fun rate x ↦ (ProbabilityTheory.poissonVector rate).real {x})
          (fun i ↦ (d i : ℝ))
          rate) =
      poissonNegLogLikelihood d (fun i ↦ (rate i : ℝ)) + poissonNegLogLikelihoodConst d := by
  -- Rewrite the finite likelihood as a product and then take logarithms factorwise.
  rw [likelihood_poissonVector_eq]
  rw [Real.log_prod (s := (Finset.univ : Finset ι))]
  · calc
      -∑ i, Real.log
          (Real.exp (-(rate i : ℝ)) * (rate i : ℝ) ^ d i / ((Nat.factorial (d i) : ℝ))) =
          ∑ i, -Real.log
            (Real.exp (-(rate i : ℝ)) * (rate i : ℝ) ^ d i / ((Nat.factorial (d i) : ℝ))) := by
        rw [← Finset.sum_neg_distrib]
      _ =
          ∑ i,
            ((rate i : ℝ) - (d i : ℝ) * Real.log (rate i : ℝ) +
              Real.log ((Nat.factorial (d i) : ℝ))) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        rw [log_massFactor_eq (k := d i) (r := rate i) (hpos i)]
        ring
      _ =
          (∑ i, ((rate i : ℝ) - (d i : ℝ) * Real.log (rate i : ℝ))) +
            ∑ i, Real.log ((Nat.factorial (d i) : ℝ)) := by
        rw [Finset.sum_add_distrib]
      _ = poissonNegLogLikelihood d (fun i ↦ (rate i : ℝ)) + poissonNegLogLikelihoodConst d := by
        rw [poissonNegLogLikelihood_def, poissonNegLogLikelihoodConst_def]
  · intro i hi
    exact div_ne_zero
      (mul_ne_zero (Real.exp_pos _).ne' (pow_ne_zero _ (hpos i).ne'))
      (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (d i)))

/-- If every observed count in `d` is strictly positive, the variable part of the Poisson
negative log-likelihood is strictly convex on the positive orthant. -/
theorem strictConvexOn_negLogLikelihood (d : ι → ℕ) (hposd : ∀ i, 0 < d i) :
    StrictConvexOn ℝ (positiveOrthant ι) (poissonNegLogLikelihood d) := by
  refine ⟨?_, ?_⟩
  · -- The positive orthant is a product of convex open rays.
    have hset : positiveOrthant ι = Set.pi Set.univ (fun _ : ι ↦ Set.Ioi (0 : ℝ)) := by
      ext x
      simp [mem_positiveOrthant_iff]
    rw [hset]
    exact
      convex_pi (s := Set.univ) (t := fun _ : ι ↦ Set.Ioi (0 : ℝ))
        (fun {_} _ ↦ convex_Ioi (0 : ℝ))
  · intro x hx y hy hxy a b ha hb hab
    -- Extract coordinatewise positivity and one coordinate where the vectors differ.
    have hxpos : ∀ i, 0 < x i := (mem_positiveOrthant_iff x).1 hx
    have hypos : ∀ i, 0 < y i := (mem_positiveOrthant_iff y).1 hy
    obtain ⟨i0, hi0⟩ : ∃ i, x i ≠ y i := by
      by_contra h
      apply hxy
      funext i
      by_contra hxyi
      exact h ⟨i, hxyi⟩
    have hsum :
        ∑ i, (a * x i + b * y i - (d i : ℝ) * Real.log (a * x i + b * y i)) <
          ∑ i,
            (a * (x i - (d i : ℝ) * Real.log (x i)) +
              b * (y i - (d i : ℝ) * Real.log (y i))) := by
      refine Finset.sum_lt_sum ?_ ?_
      · intro i hi
        have hcoord :=
          (strictConvexOn_coordinateObjective
            (a := (d i : ℝ)) (by exact_mod_cast hposd i)).convexOn
        exact hcoord.2 (hxpos i) (hypos i) ha.le hb.le hab
      · refine ⟨i0, Finset.mem_univ _, ?_⟩
        exact
          (strictConvexOn_coordinateObjective
            (a := (d i0 : ℝ)) (by exact_mod_cast hposd i0)).2
            (hxpos i0) (hypos i0) hi0 ha hb hab
    -- Sum the coordinatewise strict inequalities to recover the full objective.
    calc
      poissonNegLogLikelihood d (a • x + b • y) =
          ∑ i, (a * x i + b * y i - (d i : ℝ) * Real.log (a * x i + b * y i)) := by
        simp [poissonNegLogLikelihood_def, smul_eq_mul]
      _ <
          ∑ i,
            (a * (x i - (d i : ℝ) * Real.log (x i)) +
              b * (y i - (d i : ℝ) * Real.log (y i))) :=
        hsum
      _ =
          a * poissonNegLogLikelihood d x + b * poissonNegLogLikelihood d y := by
        rw [poissonNegLogLikelihood_def, poissonNegLogLikelihood_def]
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

/-- If every observed count is positive, the Poisson negative log-likelihood at the observed
count vector is at most its value at any rate vector in the positive orthant. -/
lemma negLogLikelihood_le_at_observedCount
    (d : ι → ℕ) (hposd : ∀ i, 0 < d i) {lambda : ι → ℝ}
    (hlambda : lambda ∈ positiveOrthant ι) :
    poissonNegLogLikelihood d (fun i ↦ (d i : ℝ)) ≤ poissonNegLogLikelihood d lambda := by
  rw [poissonNegLogLikelihood_def, poissonNegLogLikelihood_def]
  refine Finset.sum_le_sum ?_
  intro i _
  exact coordinateObjective_le_at_observedCount d hposd hlambda i

/-- The observed count vector minimizes the Poisson negative log-likelihood on the positive
orthant when every observed count is strictly positive. -/
theorem isMinOn_observedCountVector
    (d : ι → ℕ) (hposd : ∀ i, 0 < d i) :
    IsMinOn (poissonNegLogLikelihood d) (positiveOrthant ι) (fun i ↦ (d i : ℝ)) := by
  rw [isMinOn_iff]
  intro lambda hlambda
  exact negLogLikelihood_le_at_observedCount d hposd hlambda

/-- When every observed count is strictly positive, every feasible minimizer of the Poisson
negative log-likelihood on the positive orthant equals the observed count vector. -/
theorem eq_observedCountVector_of_isMinOn
    (d : ι → ℕ) (hposd : ∀ i, 0 < d i) {lambda : ι → ℝ}
    (hlambda : lambda ∈ positiveOrthant ι)
    (hmin : IsMinOn (poissonNegLogLikelihood d) (positiveOrthant ι) lambda) :
    lambda = fun i ↦ (d i : ℝ) := by
  exact
    (strictConvexOn_negLogLikelihood d hposd).eq_of_isMinOn
      hmin (isMinOn_observedCountVector d hposd) hlambda
      (observedCountVector_mem_positiveOrthant d hposd)

/-- The observed count vector `d` maximizes the finite Poisson vector likelihood over all
nonnegative rate vectors. -/
theorem isMLE_observedCountVector (d : ι → ℕ) :
    ProbabilityTheory.IsMLE
      (ProbabilityTheory.likelihood
        (fun rate x ↦ (ProbabilityTheory.poissonVector rate).real {x})
        (fun i ↦ (d i : ℝ)))
      (fun i ↦ (d i : ℝ≥0)) := by
  -- Compare the masses directly so the argument also applies at zero rates.
  rw [ProbabilityTheory.isMLE_iff, isMaxOn_univ_iff]
  intro rate
  rw [likelihood_poissonVector_eq, likelihood_poissonVector_eq]
  refine Finset.prod_le_prod₀ ?_ ?_
  · intro i hi
    positivity
  · intro i hi
    simpa using massFactor_le_at_count (d i) (rate i)

end PoissonLikelihood
