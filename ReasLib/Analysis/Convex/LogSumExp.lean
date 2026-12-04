/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import ReasLib.Analysis.Convex.Subdifferential.InnerProduct.CoordinatewiseMax
public import ReasLib.Data.Real.Positive
import Mathlib.Tactic.Ring
import ReasLib.Analysis.Convex.GeometricMean

/-!
# Convexity and smoothing by log-sum-exp

The logarithm of the sum of exponentials of a nonempty finite family of
convex functions is convex on their common domain. On finite coordinate
vectors, log-sum-exp is twice continuously differentiable when the index
type is nonempty. A weighted variance bound controls the variance by
the square of the largest absolute coordinate.

At scale `μ > 0`, adding a constant to every coordinate adds the same
constant to scaled log-sum-exp and preserves its Fréchet derivative.
Subtracting the largest coordinate leaves a residual value between
zero and `μ log m` for a nonempty family of size `m`.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization* (2004), Chapters 3 and 5–7.
-/

namespace ReasLib.Analysis.Convex

open scoped BigOperators

variable {ι E : Type*}

/-- At each point, the sum of a nonempty finite family of real exponentials is strictly positive. -/
private lemma sum_exp_pos
    {t : Finset ι} (ht : t.Nonempty) (f : ι → E → ℝ) (x : E) :
    0 < ∑ i ∈ t, Real.exp (f i x) := by
  -- Every summand is positive, so the whole finite sum is positive on a nonempty index set.
  exact Finset.sum_pos (fun i _ ↦ Real.exp_pos (f i x)) ht

/-- For positive bases, the logarithm of the product of two real powers is the sum of the
logarithms of the bases weighted by their respective exponents. -/
private lemma log_rpow_mul_rpow
    {A B a b : ℝ} (hA : 0 < A) (hB : 0 < B) :
    Real.log (A ^ a * B ^ b) = a * Real.log A + b * Real.log B := by
  -- Positivity lets us expand the logarithm across the product and then across each power.
  rw [Real.log_mul (Real.rpow_pos_of_pos hA a).ne' (Real.rpow_pos_of_pos hB b).ne',
    Real.log_rpow hA, Real.log_rpow hB]

variable [AddCommMonoid E] [Module ℝ E]

/-- For a convex function on a common domain, exponentiating the two-point convexity
inequality bounds the exponential by a weighted geometric mean. -/
private lemma exp_convex_combination_le
    {s : Set E} {g : E → ℝ} (hg : ConvexOn ℝ s g)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Real.exp (g (a • x + b • y)) ≤ (Real.exp (g x)) ^ a * (Real.exp (g y)) ^ b := by
  -- Rewrite the convexity bound into the multiplicative exponential form used later in the sum.
  have hconv : g (a • x + b • y) ≤ a * g x + b * g y := by
    simpa [smul_eq_mul] using hg.2 hx hy ha hb hab
  calc
    Real.exp (g (a • x + b • y)) ≤ Real.exp (a * g x + b * g y) := Real.exp_le_exp.mpr hconv
    _ = Real.exp (a * g x) * Real.exp (b * g y) := by rw [Real.exp_add]
    _ = (Real.exp (g x)) ^ a * (Real.exp (g y)) ^ b := by
      rw [mul_comm a (g x), mul_comm b (g y), Real.exp_mul, Real.exp_mul]

/-- The log-sum-exp of a nonempty finite family of functions convex on `s` is convex on `s`. -/
public theorem _root_.convexOn_log_sum_exp_of_convexOn
    (s : Set E) {t : Finset ι} {f : ι → E → ℝ}
    (ht : t.Nonempty) (hf : ∀ i ∈ t, ConvexOn ℝ s (f i)) :
    ConvexOn ℝ s (fun x ↦ Real.log (∑ i ∈ t, Real.exp (f i x))) := by
  refine ⟨?_, ?_⟩
  · -- Any one family member already carries the common-domain convexity of `s`.
    rcases ht with ⟨i, hi⟩
    exact (hf i hi).1
  · intro x hx y hy a b ha hb hab
    -- Rewrite scalar multiplication on `ℝ` as ordinary multiplication before the final estimate.
    simp only [smul_eq_mul]
    by_cases ha0 : a = 0
    · -- Endpoint `a = 0`: the convex combination collapses to `y`.
      subst a
      have hb1 : b = 1 := by simpa using hab
      simp [hb1]
    · by_cases hb0 : b = 0
      · -- Endpoint `b = 0`: the convex combination collapses to `x`.
        subst b
        have ha1 : a = 1 := by simpa using hab
        simp [ha1]
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (fun h ↦ ha0 h.symm)
        have hb_pos : 0 < b := lt_of_le_of_ne hb (fun h ↦ hb0 h.symm)
        have hsum_le_weighted :
            ∑ i ∈ t, Real.exp (f i (a • x + b • y))
              ≤ ∑ i ∈ t, (Real.exp (f i x)) ^ a * (Real.exp (f i y)) ^ b := by
          -- Sum the pointwise convexity estimates after exponentiating each one.
          refine Finset.sum_le_sum ?_
          intro i hi
          exact exp_convex_combination_le (hf i hi) hx hy ha hb hab
        have hweighted :
            ∑ i ∈ t, (Real.exp (f i x)) ^ a * (Real.exp (f i y)) ^ b
              ≤ (∑ i ∈ t, Real.exp (f i x)) ^ a * (∑ i ∈ t, Real.exp (f i y)) ^ b := by
          -- Apply the finite weighted geometric-mean inequality.
          exact
            Real.sum_rpow_mul_rpow_le t ha_pos hb_pos hab
              (fun i ↦ Real.exp (f i x)) (fun i ↦ Real.exp (f i y))
              (fun _ _ ↦ (Real.exp_pos _).le) (fun _ _ ↦ (Real.exp_pos _).le)
        have hsum_pos_xy : 0 < ∑ i ∈ t, Real.exp (f i (a • x + b • y)) :=
          sum_exp_pos ht f (a • x + b • y)
        have hsum_pos_x : 0 < ∑ i ∈ t, Real.exp (f i x) := sum_exp_pos ht f x
        have hsum_pos_y : 0 < ∑ i ∈ t, Real.exp (f i y) := sum_exp_pos ht f y
        calc
          Real.log (∑ i ∈ t, Real.exp (f i (a • x + b • y)))
              ≤ Real.log ((∑ i ∈ t, Real.exp (f i x)) ^ a * (∑ i ∈ t, Real.exp (f i y)) ^ b) :=
            Real.log_le_log hsum_pos_xy (hsum_le_weighted.trans hweighted)
          _ = a * Real.log (∑ i ∈ t, Real.exp (f i x))
                + b * Real.log (∑ i ∈ t, Real.exp (f i y)) :=
            log_rpow_mul_rpow hsum_pos_x hsum_pos_y

end ReasLib.Analysis.Convex

@[expose] public section

noncomputable section

open scoped BigOperators

universe v

variable {ι : Type v} [Fintype ι]

/-- The finite-family log-sum-exp function `x ↦ log (∑ i, exp (x i))` on
`EuclideanSpace ℝ ι`. Taking `ι = Fin n` gives the `n`-variable formula. -/
def logSumExp : EuclideanSpace ℝ ι → ℝ :=
  fun x ↦ Real.log (∑ i : ι, Real.exp (x i))

/-- Evaluating `logSumExp` at `x` gives `log (∑ i, exp (x i))`. -/
@[simp] theorem logSumExp_apply (x : EuclideanSpace ℝ ι) :
    logSumExp x = Real.log (∑ i : ι, Real.exp (x i)) :=
  rfl

/-- The finite-family log-sum-exp function is twice continuously differentiable when the
index type is nonempty. -/
theorem contDiff_two_logSumExp [Nonempty ι] :
    ContDiff ℝ 2 (logSumExp : EuclideanSpace ℝ ι → ℝ) := by
  refine ContDiff.log ?_ ?_
  · refine ContDiff.sum ?_
    intro i hi
    have h := Real.contDiff_exp.comp (n := 2) (EuclideanSpace.proj i).contDiff
    simpa only [Function.comp_def] using! h
  · intro x
    exact (ReasLib.Analysis.Convex.sum_exp_pos Finset.univ_nonempty
      (fun i (y : EuclideanSpace ℝ ι) ↦ y i) x).ne'

/-- For nonnegative weights summing to one, the weighted variance is bounded by the square
of the largest absolute coordinate of the vector. -/
theorem weighted_variance_le_sup_sq
    [Nonempty ι]
    (p : ι → ℝ) (h : EuclideanSpace ℝ (ι))
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : ι, p i = 1) :
    (∑ i : ι, p i * (h i) ^ (2 : ℕ)) - (∑ i : ι, p i * h i) ^ (2 : ℕ) ≤
      (Finset.univ.sup' Finset.univ_nonempty fun i : ι ↦ |h i|) ^ (2 : ℕ) := by
  -- The variance term is controlled by the second moment, and each squared coordinate is
  -- bounded by the squared maximal absolute coordinate.
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : ι ↦ |h i|
  have hvar_le :
      (∑ i : ι, p i * (h i) ^ (2 : ℕ)) - (∑ i : ι, p i * h i) ^ (2 : ℕ) ≤
        ∑ i : ι, p i * (h i) ^ (2 : ℕ) := by
    nlinarith
  have hmoment_le :
      ∑ i : ι, p i * (h i) ^ (2 : ℕ) ≤ ∑ i : ι, p i * M ^ (2 : ℕ) := by
    refine Finset.sum_le_sum ?_
    intro i hi
    have hi_le : |h i| ≤ M := by
      exact Finset.le_sup' (fun j : ι ↦ |h j|) (Finset.mem_univ i)
    have hM_nonneg : 0 ≤ M := by
      exact le_trans (abs_nonneg (h i)) hi_le
    have habs_sq_le : |h i| ^ (2 : ℕ) ≤ M ^ (2 : ℕ) := by
      have hmul :
          |h i| * |h i| ≤ M * M := by
        exact mul_le_mul hi_le hi_le (abs_nonneg (h i)) hM_nonneg
      simpa [pow_two] using hmul
    have hsquare_eq : (h i) ^ (2 : ℕ) = |h i| ^ (2 : ℕ) := by
      simp [pow_two]
    have hsquare_le : (h i) ^ (2 : ℕ) ≤ M ^ (2 : ℕ) := by
      rw [hsquare_eq]
      exact habs_sq_le
    exact mul_le_mul_of_nonneg_left hsquare_le (hp_nonneg i)
  have hmoment_eq :
      ∑ i : ι, p i * M ^ (2 : ℕ) = M ^ (2 : ℕ) := by
    calc
      ∑ i : ι, p i * M ^ (2 : ℕ) = (∑ i : ι, p i) * M ^ (2 : ℕ) := by
        rw [Finset.sum_mul]
      _ = M ^ (2 : ℕ) := by
        rw [hp_sum, one_mul]
  calc
    (∑ i : ι, p i * (h i) ^ (2 : ℕ)) - (∑ i : ι, p i * h i) ^ (2 : ℕ)
        ≤ ∑ i : ι, p i * (h i) ^ (2 : ℕ) := hvar_le
    _ ≤ ∑ i : ι, p i * M ^ (2 : ℕ) := hmoment_le
    _ = M ^ (2 : ℕ) := hmoment_eq

/-- The log-sum-exp smoothing potential
`η_μ(u) = μ log (∑ⱼ exp (uⱼ / μ))` on a finite score family for a positive smoothing parameter
`μ`. -/
def η (μ : PosReal) (u : EuclideanSpace ℝ ι) : ℝ :=
  (μ : ℝ) * logSumExp (WithLp.toLp 2 (fun j : ι ↦ u j / (μ : ℝ)))

/-- Evaluating `η μ` at `u` gives the defining log-sum-exp formula
`μ log (∑ⱼ exp (uⱼ / μ))`. -/
theorem eta_apply (μ : PosReal) (u : EuclideanSpace ℝ ι) :
    η μ u = (μ : ℝ) * Real.log (∑ j : ι, Real.exp (u j / (μ : ℝ))) :=
  rfl

section

variable {m : ℕ} [NeZero m]

/-- The finite exponential denominator in `η μ x` is strictly
positive. -/
theorem eta_sum_exp_pos
    (μ : PosReal) (x : EuclideanSpace ℝ (Fin m)) :
    0 < ∑ j : Fin m, Real.exp (x j / (μ : ℝ)) := by
  let j0 : Fin m := ⟨0, Nat.pos_of_neZero m⟩
  -- A single strictly positive exponential term keeps the whole finite sum positive.
  refine Finset.sum_pos' ?_ ?_
  · intro j hj
    exact Real.exp_nonneg (x j / (μ : ℝ))
  · exact ⟨j0, Finset.mem_univ j0, Real.exp_pos (x j0 / (μ : ℝ))⟩

/-- Uniformly shifting every coordinate by `c` adds exactly `c` to
`η μ`. -/
theorem eta_add_constant
    (μ : PosReal) (x : EuclideanSpace ℝ (Fin m)) (c : ℝ) :
    η μ (x + EuclideanSpace.const c) = c + η μ x := by
  have hμ_ne : (μ : ℝ) ≠ 0 := ne_of_gt μ.property
  have hsum_pos : 0 < ∑ j : Fin m, Real.exp (x j / (μ : ℝ)) :=
    eta_sum_exp_pos μ x
  have hshifted_sum :
      ∑ j : Fin m, Real.exp ((x + EuclideanSpace.const c : EuclideanSpace ℝ (Fin m)) j / (μ : ℝ)) =
        Real.exp (c / (μ : ℝ)) * ∑ j : Fin m, Real.exp (x j / (μ : ℝ)) := by
    -- Rewrite each shifted coordinate as `x j + c`, then factor the common exponential term.
    calc
      ∑ j : Fin m, Real.exp ((x + EuclideanSpace.const c : EuclideanSpace ℝ (Fin m)) j / (μ : ℝ))
          = ∑ j : Fin m, Real.exp (c / (μ : ℝ)) * Real.exp (x j / (μ : ℝ)) := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              rw [PiLp.add_apply, EuclideanSpace.const_apply, add_div, Real.exp_add, mul_comm]
      _ = Real.exp (c / (μ : ℝ)) * ∑ j : Fin m, Real.exp (x j / (μ : ℝ)) := by
            rw [Finset.mul_sum]
  have hexp_ne : Real.exp (c / (μ : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
  have hmul : (μ : ℝ) * (c / (μ : ℝ)) = c := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hμ_ne]
  -- Pull the multiplicative exponential factor out of `log`, then simplify `μ * (c / μ)`.
  calc
    η μ (x + EuclideanSpace.const c)
        = (μ : ℝ) *
            Real.log
              (Real.exp (c / (μ : ℝ)) *
                ∑ j : Fin m, Real.exp (x j / (μ : ℝ))) := by
            rw [eta_apply, hshifted_sum]
    _ = (μ : ℝ) *
          (Real.log (Real.exp (c / (μ : ℝ))) +
            Real.log (∑ j : Fin m, Real.exp (x j / (μ : ℝ)))) := by
          rw [Real.log_mul hexp_ne hsum_pos.ne']
    _ = (μ : ℝ) * (c / (μ : ℝ) + Real.log (∑ j : Fin m, Real.exp (x j / (μ : ℝ)))) := by
          rw [Real.log_exp]
    _ = (μ : ℝ) * (c / (μ : ℝ)) +
          (μ : ℝ) * Real.log (∑ j : Fin m, Real.exp (x j / (μ : ℝ))) := by
          ring
    _ = c + (μ : ℝ) * Real.log (∑ j : Fin m, Real.exp (x j / (μ : ℝ))) := by
          rw [hmul]
    _ = c + η μ x := by
          rw [eta_apply]

/-- If `v` is obtained from `u` by subtracting the maximal coordinate
`coordinateMaximum u` from every component, then the log-sum-exp potential satisfies
`η(u) = coordinateMaximum u + η(v)`. -/
-- Proof sketch: factor `exp (coordinateMaximum u / μ)` out of the finite sum
-- `∑ⱼ exp (uⱼ / μ)`, rewrite the remaining summand using
-- `centeredByCoordinateMaximum_apply`, and then apply `Real.log_mul` to pull out the additive
-- term `coordinateMaximum u`.
theorem eta_eq_coordinateMaximum_add_eta_centered
    (μ : PosReal) (u : EuclideanSpace ℝ (Fin m)) :
    η μ u = coordinateMaximum u + η μ (centeredByCoordinateMaximum u) := by
  -- Rewrite `u` as its centered part plus the uniform maximum shift.
  calc
    η μ u =
        η μ (centeredByCoordinateMaximum u + EuclideanSpace.const (coordinateMaximum u)) := by
      rw [centeredByCoordinateMaximum_add_coordinateMaximum u]
    _ = coordinateMaximum u + η μ (centeredByCoordinateMaximum u) := by
      simpa using
        eta_add_constant μ (centeredByCoordinateMaximum u) (coordinateMaximum u)

/-- After subtracting the maximal coordinate from a nonempty family of `m` real scores, the
log-sum-exp potential with positive parameter `μ` lies between zero and `μ log m`. -/
lemma eta_centeredByCoordinateMaximum_bounds
    (μ : PosReal) (u : EuclideanSpace ℝ (Fin m)) :
    0 ≤ η μ (centeredByCoordinateMaximum u) ∧
      η μ (centeredByCoordinateMaximum u) ≤ (μ : ℝ) * Real.log (m : ℝ) := by
  obtain ⟨jmax, -, hjmax⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin m ↦ u j)
  have hmu_nonneg : 0 ≤ (μ : ℝ) := le_of_lt μ.property
  have hzero : centeredByCoordinateMaximum u jmax = 0 := by
    -- At a maximizing coordinate, centering subtracts the coordinate from itself.
    rw [centeredByCoordinateMaximum_apply, coordinateMaximum_def, hjmax]
    simp
  have hcentered_nonpos (j : Fin m) : centeredByCoordinateMaximum u j ≤ 0 := by
    -- Every centered coordinate is the original coordinate minus an upper bound for that
    -- coordinate.
    rw [centeredByCoordinateMaximum_apply]
    exact sub_nonpos.mpr <|
      by simpa [coordinateMaximum_def] using
        (Finset.le_sup' (f := fun k : Fin m ↦ u k) (Finset.mem_univ j))
  have hsum_ge_one :
      1 ≤ ∑ j : Fin m, Real.exp (centeredByCoordinateMaximum u j / (μ : ℝ)) := by
    have hsingle :
        Real.exp (centeredByCoordinateMaximum u jmax / (μ : ℝ)) ≤
          ∑ j : Fin m, Real.exp (centeredByCoordinateMaximum u j / (μ : ℝ)) := by
      -- The maximizing coordinate contributes one full `exp 0 = 1` term to the sum.
      simpa using
        (Finset.single_le_sum
          (f := fun j : Fin m ↦ Real.exp (centeredByCoordinateMaximum u j / (μ : ℝ)))
          (fun j _ ↦ Real.exp_nonneg _)
          (Finset.mem_univ jmax))
    calc
      1 = Real.exp (centeredByCoordinateMaximum u jmax / (μ : ℝ)) := by
        rw [hzero]
        simp
      _ ≤ ∑ j : Fin m, Real.exp (centeredByCoordinateMaximum u j / (μ : ℝ)) := hsingle
  have hsum_le_card :
      ∑ j : Fin m, Real.exp (centeredByCoordinateMaximum u j / (μ : ℝ)) ≤ (m : ℝ) := by
    -- Each centered exponent is at most `exp 0 = 1`, so the whole sum is bounded by the number
    -- of coordinates.
    calc
      ∑ j : Fin m, Real.exp (centeredByCoordinateMaximum u j / (μ : ℝ)) ≤
          ∑ j : Fin m, (1 : ℝ) := by
        exact Finset.sum_le_sum fun j _ ↦ by
          have hdiv_nonpos :
              centeredByCoordinateMaximum u j / (μ : ℝ) ≤ 0 := by
            rw [div_eq_mul_inv]
            exact mul_nonpos_of_nonpos_of_nonneg (hcentered_nonpos j)
              (inv_nonneg.mpr hmu_nonneg)
          have hexp_le :
              Real.exp (centeredByCoordinateMaximum u j / (μ : ℝ)) ≤ Real.exp 0 := by
            exact Real.exp_le_exp.mpr hdiv_nonpos
          simpa using hexp_le
      _ = (m : ℝ) := by simp
  have hlower : 0 ≤ η μ (centeredByCoordinateMaximum u) := by
    -- A sum at least `1` has nonnegative logarithm, and `μ` is positive.
    rw [eta_apply]
    exact mul_nonneg hmu_nonneg (Real.log_nonneg hsum_ge_one)
  have hupper : η μ (centeredByCoordinateMaximum u) ≤ (μ : ℝ) * Real.log (m : ℝ) := by
    -- Monotonicity of `log` transfers the cardinality bound to the centered remainder.
    rw [eta_apply]
    have hsum_pos :
        0 < ∑ j : Fin m, Real.exp (centeredByCoordinateMaximum u j / (μ : ℝ)) :=
      eta_sum_exp_pos μ (centeredByCoordinateMaximum u)
    have hlog_le :
        Real.log (∑ j : Fin m, Real.exp (centeredByCoordinateMaximum u j / (μ : ℝ))) ≤
          Real.log (m : ℝ) := by
      exact Real.log_le_log hsum_pos hsum_le_card
    exact mul_le_mul_of_nonneg_left hlog_le hmu_nonneg
  exact ⟨hlower, hupper⟩

end

/-- The finite exponential sum `∑ exp(s j / μ)` is positive for a positive index count
and any real temperature `μ`. -/
public theorem sum_exp_div_pos (m : ℕ) (μ : ℝ) (s : Fin m → ℝ) (hm : 0 < m) :
    0 < ∑ j : Fin m, Real.exp (s j / μ) := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := by
    simp
  have hpos : 0 < (Finset.univ.sum fun j : Fin m => Real.exp (s j / μ)) := by
    refine
      Finset.sum_pos (s := (Finset.univ : Finset (Fin m))) (f := fun j => Real.exp (s j / μ))
        (by
          intro j hj
          simpa using (Real.exp_pos (s j / μ)))
        hne
  simpa using hpos

namespace ReasLib.Analysis.Convex

/-- Rewrite the log-sum-exp shift
`∑ exp((t_j - μ log m)/μ) = (1/m) * ∑ exp(t_j/μ)` for `m > 0` and `μ ≠ 0`. -/
theorem sum_exp_div_sub_log_card (m : ℕ) (μ : ℝ) (t : Fin m → ℝ)
    (hm : 0 < m) (hμ : μ ≠ 0) :
    (∑ j : Fin m, Real.exp ((t j - μ * Real.log (m : ℝ)) / μ)) =
      (1 / (m : ℝ)) * ∑ j : Fin m, Real.exp (t j / μ) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  calc
    (∑ j : Fin m, Real.exp ((t j - μ * Real.log (m : ℝ)) / μ)) =
        ∑ j : Fin m, Real.exp (t j / μ) / (m : ℝ) := by
      simp only [sub_div, mul_div_cancel_left₀ _ hμ, Real.exp_sub, Real.exp_log hmR]
    _ = (1 / (m : ℝ)) * ∑ j : Fin m, Real.exp (t j / μ) := by
      rw [← Finset.sum_div, one_div, div_eq_mul_inv, mul_comm]

/-- Scaled log-sum-exp of a finite coordinate vector, using real division and logarithm. -/
noncomputable def scaledLogSumExp (m : ℕ) (μ : ℝ) (u : Fin m → ℝ) : ℝ :=
  μ * _root_.logSumExp (WithLp.toLp 2 (fun j => u j / μ))

/-- Scaled log-sum-exp is the scale times the logarithm of the sum of the divided exponentials. -/
theorem scaledLogSumExp_apply (m : ℕ) (μ : ℝ) (u : Fin m → ℝ) :
    scaledLogSumExp m μ u = μ * Real.log (∑ j, Real.exp (u j / μ)) :=
  rfl

/-- Shifting the input of log-sum-exp by a constant adds that constant. -/
lemma scaledLogSumExp_add_const (m : ℕ) (μ : ℝ) (hm : 0 < m) (hμ : 0 < μ)
    (u : Fin m → ℝ) (c : ℝ) :
    scaledLogSumExp m μ (fun j => u j + c) = c + scaledLogSumExp m μ u := by
  classical
  have hμne : μ ≠ 0 := ne_of_gt hμ
  have hsum_pos : 0 < ∑ j, Real.exp (u j / μ) := by
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ Real.exp (u i / μ) := by
      intro i hi
      exact (Real.exp_pos _).le
    have hmem : (⟨0, hm⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) := by
      simp
    have hle : Real.exp (u ⟨0, hm⟩ / μ) ≤ ∑ j, Real.exp (u j / μ) := by
      have hle' :=
        (Finset.single_le_sum (s := (Finset.univ : Finset (Fin m)))
          (f := fun i => Real.exp (u i / μ)) hnonneg hmem)
      simpa using hle'
    have hpos : 0 < Real.exp (u ⟨0, hm⟩ / μ) := Real.exp_pos _
    exact lt_of_lt_of_le hpos hle
  have hsum_ne : (∑ j, Real.exp (u j / μ)) ≠ 0 := ne_of_gt hsum_pos
  have hexp_ne : Real.exp (c / μ) ≠ 0 := Real.exp_ne_zero _
  have hsum : (∑ j, Real.exp ((u j + c) / μ)) =
      (∑ j, Real.exp (u j / μ)) * Real.exp (c / μ) := by
    calc
      (∑ j, Real.exp ((u j + c) / μ)) =
          ∑ j, Real.exp (u j / μ) * Real.exp (c / μ) := by
        simp [add_div, Real.exp_add, mul_comm]
      _ = (∑ j, Real.exp (u j / μ)) * Real.exp (c / μ) := by
        symm
        simpa using
          (Finset.sum_mul (s := (Finset.univ : Finset (Fin m)))
            (f := fun j => Real.exp (u j / μ)) (a := Real.exp (c / μ)))
  calc
    scaledLogSumExp m μ (fun j => u j + c) =
        μ * Real.log ((∑ j, Real.exp (u j / μ)) * Real.exp (c / μ)) := by
      simp [scaledLogSumExp_apply, hsum]
    _ = μ * Real.log (Real.exp (c / μ) * ∑ j, Real.exp (u j / μ)) := by
      simp [mul_comm]
    _ = μ * (Real.log (Real.exp (c / μ)) + Real.log (∑ j, Real.exp (u j / μ))) := by
      have hlog :=
        Real.log_mul (x := Real.exp (c / μ)) (y := ∑ j, Real.exp (u j / μ)) hexp_ne hsum_ne
      simpa using congrArg (fun t => μ * t) hlog
    _ = μ * ((c / μ) + Real.log (∑ j, Real.exp (u j / μ))) := by
      simp [Real.log_exp]
    _ = c + scaledLogSumExp m μ u := by
      simp [scaledLogSumExp_apply, mul_add, mul_div_cancel₀, hμne]

/-- The derivative of log-sum-exp is invariant under constant shifts. -/
lemma fderiv_scaledLogSumExp_add_const (m : ℕ) (μ : ℝ) (hm : 0 < m) (hμ : 0 < μ)
    (u : Fin m → ℝ) (c : ℝ) :
    fderiv ℝ (scaledLogSumExp m μ) (u + fun _ => c) = fderiv ℝ (scaledLogSumExp m μ) u := by
  classical
  have hfun : (fun x : Fin m → ℝ => scaledLogSumExp m μ (x + fun _ => c)) =
      fun x => c + scaledLogSumExp m μ x := by
    funext x
    exact scaledLogSumExp_add_const (m := m) (μ := μ) hm hμ x c
  calc
    fderiv ℝ (scaledLogSumExp m μ) (u + fun _ => c) =
        fderiv ℝ (fun x => scaledLogSumExp m μ (x + fun _ => c)) u := by
      simpa using
        (fderiv_comp_add_right (f := scaledLogSumExp m μ) (x := u) (a := fun _ => c)).symm
    _ = fderiv ℝ (fun x => c + scaledLogSumExp m μ x) u := by
      simp [hfun]
    _ = fderiv ℝ (scaledLogSumExp m μ) u := by
      simp [fderiv_const_add]

/-- For positive scale, subtracting the maximum coordinate preserves the Fréchet derivative
of scaled log-sum-exp and lowers its value by that maximum. The empty family uses the real
supremum of the empty set. -/
theorem scaledLogSumExp_shift_max (m : ℕ) (μ : ℝ) (hμ : 0 < μ) (u : Fin m → ℝ) :
    let ubar : ℝ := sSup (Set.range u)
    let v : Fin m → ℝ := fun j => u j - ubar
    scaledLogSumExp m μ u = ubar + scaledLogSumExp m μ v ∧
      fderiv ℝ (scaledLogSumExp m μ) u = fderiv ℝ (scaledLogSumExp m μ) v := by
  classical
  cases m with
  | zero =>
      simp [scaledLogSumExp_apply]
  | succ m' =>
      change
        (scaledLogSumExp (m' + 1) μ u =
            sSup (Set.range u) + scaledLogSumExp (m' + 1) μ (fun j ↦ u j - sSup (Set.range u))) ∧
          fderiv ℝ (scaledLogSumExp (m' + 1) μ) u =
            fderiv ℝ (scaledLogSumExp (m' + 1) μ) (fun j ↦ u j - sSup (Set.range u))
      set ubar : ℝ := sSup (Set.range u)
      set v : Fin (m' + 1) → ℝ := fun j => u j - ubar
      have hv : (fun j => v j + ubar) = u := by
        funext j
        simp [v, ubar]
      have hv' : v + (fun _ => ubar) = u := by
        funext j
        simp [v, ubar]
      have hshift :=
        scaledLogSumExp_add_const (m := m' + 1) (μ := μ) (hm := Nat.succ_pos m') hμ v ubar
      have hderiv :=
        fderiv_scaledLogSumExp_add_const (m := m' + 1) (μ := μ) (hm := Nat.succ_pos m') hμ v ubar
      refine And.intro ?h1 ?h2
      · simpa [hv] using hshift
      · simpa [hv'] using hderiv

end ReasLib.Analysis.Convex
