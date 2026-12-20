/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Jensen
public import ReasLib.Analysis.Convex.RegularizedMax.Gradient
public import ReasLib.Optimization.Duality.SmoothedPrimalDualGap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Weighted linearizations of a smoothed primal objective

A maximizing dual branch supplies one dual point at each primal sample.
The average with normalized weights proportional to `i + 1` is feasible
when the dual feasible set is convex. The weighted sum of primal tangent
models is bounded by the total weight times the unregularized dual slice
evaluated at that average. The inequality uses convexity of the offsets
and a nonnegative strongly convex dual prox function.

## References

* Yurii Nesterov, *Smooth minimization of non-smooth functions*, Section 4.
-/

public section

open scoped BigOperators

namespace ReasLib.Optimization.Duality

variable {E1 E2 : Type*}
  [NormedAddCommGroup E1] [NormedSpace ℝ E1]
  [NormedAddCommGroup E2] [NormedSpace ℝ E2]

/-- The linearly weighted average of the first `N + 1` values of a maximizing branch
`uμ` at the samples `xSeq` belongs to the convex dual feasible set `Q2`. -/
@[expose] noncomputable def averagedArgmax
    [FiniteDimensional ℝ E1] [FiniteDimensional ℝ E2]
    (Q2 : Set E2) (A : E1 →L[ℝ] StrongDual ℝ E2) (phihat d2 : E2 → ℝ) (μ : ℝ)
    (uμ : E1 → E2) (xSeq : ℕ → E1) (N : ℕ) (hQ2_convex : Convex ℝ Q2)
    (hmax : ∀ x, uμ x ∈ smoothedPrimalObjectiveArgmax A Q2 phihat d2 μ x) : Q2 :=
  ⟨∑ i ∈ Finset.range (N + 1), linearAverageWeight N i • uμ (xSeq i),
    hQ2_convex.sum_mem (fun i _ => linearAverageWeight_nonneg N i)
      (sum_range_linearAverageWeight N) (fun i _ => (hmax (xSeq i)).1)⟩

/-- Coercing the feasible average to the dual space gives the finite weighted sum
of the selected maximizers at the samples. -/
@[simp] theorem averagedArgmax_coe
    [FiniteDimensional ℝ E1] [FiniteDimensional ℝ E2]
    (Q2 : Set E2) (A : E1 →L[ℝ] StrongDual ℝ E2) (phihat d2 : E2 → ℝ) (μ : ℝ)
    (uμ : E1 → E2) (xSeq : ℕ → E1) (N : ℕ) (hQ2_convex : Convex ℝ Q2)
    (hmax : ∀ x, uμ x ∈ smoothedPrimalObjectiveArgmax A Q2 phihat d2 μ x) :
    (averagedArgmax Q2 A phihat d2 μ uμ xSeq N hQ2_convex hmax : E2) =
      ∑ i ∈ Finset.range (N + 1), linearAverageWeight N i • uμ (xSeq i) :=
  rfl

/-- For a convex offset differentiable on the open primal domain and a nonnegative
strongly convex dual prox function with positive smoothing and modulus, the sum
of the primal tangents with weights `i + 1` is bounded by the total weight times the
unpenalized dual slice at the feasible average `hatu`. The average uses the
normalized weights and the specified maximizing branch. -/
theorem weightedLinearization_le_of_argmax
    [FiniteDimensional ℝ E1] [FiniteDimensional ℝ E2]
    (Q1 : Set E1) (Q2 : Set E2)
    (A : E1 →L[ℝ] StrongDual ℝ E2) (fhat : E1 → ℝ) (phihat d2 : E2 → ℝ) (μ σ2 : ℝ)
    (uμ : E1 → E2) (xSeq : ℕ → Q1) (N : ℕ) (hatu : Q2)
    (hhatudef : (hatu : E2) =
      ∑ i ∈ Finset.range (N + 1), linearAverageWeight N i • uμ (xSeq i : E1))
    (hQ1_open : IsOpen Q1) (hQ1_convex : Convex ℝ Q1)
    (hfhat_convex : ConvexOn ℝ Q1 fhat) (hfhat_diff : DifferentiableOn ℝ fhat Q1)
    (hphihat_convex : ConvexOn ℝ Q2 phihat)
    (hμ : 0 < μ) (hσ2 : 0 < σ2) (hconv : StrongConvexOn Q2 σ2 d2)
    (hd2_nonneg : ∀ u ∈ Q2, 0 ≤ d2 u)
    (hmax : ∀ x, uμ x ∈ smoothedPrimalObjectiveArgmax A Q2 phihat d2 μ x) :
    ∀ x ∈ Q1,
      (∑ i ∈ Finset.range (N + 1),
        ((i : ℝ) + 1) *
          (smoothedPrimalObjective A Q2 fhat phihat d2 μ (xSeq i : E1) +
            fderiv ℝ (smoothedPrimalObjective A Q2 fhat phihat d2 μ) (xSeq i : E1)
              (x - xSeq i))) ≤
        ((N : ℝ) + 1) * ((N : ℝ) + 2) / 2 * (fhat x + A x hatu - phihat hatu) := by
  intro x hx
  let denom : ℝ := ((N : ℝ) + 1) * ((N : ℝ) + 2)
  have hdenom : 0 < denom := by dsimp [denom]; positivity
  let u : ℕ → E2 := fun i => uμ (xSeq i : E1)
  have hscale (g : ℕ → ℝ) :
      (∑ i ∈ Finset.range (N + 1), ((i : ℝ) + 1) * g i) =
        (denom / 2) * ∑ i ∈ Finset.range (N + 1), linearAverageWeight N i * g i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change ((i : ℝ) + 1) * g i = denom / 2 * (2 * ((i : ℝ) + 1) / denom * g i)
    field_simp [hdenom.ne']
  have hJensen : phihat hatu ≤
      ∑ i ∈ Finset.range (N + 1), linearAverageWeight N i * phihat (u i) := by
    rw [hhatudef]
    simpa only [smul_eq_mul] using
      (hphihat_convex.map_sum_le (t := Finset.range (N + 1))
        (w := linearAverageWeight N) (p := u)
        (fun i _ => linearAverageWeight_nonneg N i) (sum_range_linearAverageWeight N)
        (fun i _ => (hmax (xSeq i)).1))
  have hcoupling :
      (∑ i ∈ Finset.range (N + 1), ((i : ℝ) + 1) * A x (u i)) =
        (denom / 2) * A x hatu := by
    rw [hscale, hhatudef]
    simp only [map_sum, map_smul, smul_eq_mul, u]
  have hoffset :
      (∑ i ∈ Finset.range (N + 1), ((i : ℝ) + 1) * fhat x) = (denom / 2) * fhat x := by
    rw [← Finset.sum_mul, sum_range_add_one_cast]
  have hpenalty :
      (denom / 2) * phihat hatu ≤
        ∑ i ∈ Finset.range (N + 1), ((i : ℝ) + 1) * phihat (u i) := by
    rw [hscale]
    exact mul_le_mul_of_nonneg_left hJensen (div_nonneg hdenom.le (by positivity))
  calc
    _ ≤ ∑ i ∈ Finset.range (N + 1), ((i : ℝ) + 1) * (fhat x + A x (u i) - phihat (u i)) := by
      apply Finset.sum_le_sum
      intro i _
      have hy := (xSeq i).property
      have hdiff := (hfhat_diff (xSeq i) hy).differentiableAt (hQ1_open.mem_nhds hy)
      exact mul_le_mul_of_nonneg_left
        (smoothedPrimalObjective_linearization_le_of_argmax A hphihat_convex hconv hμ hσ2
          hmax hd2_nonneg ⟨hQ1_convex, hfhat_convex.2⟩ hx hy hdiff) (by positivity)
    _ = (denom / 2) * fhat x + (denom / 2) * A x hatu -
          ∑ i ∈ Finset.range (N + 1), ((i : ℝ) + 1) * phihat (u i) := by
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        hoffset, hcoupling]
    _ ≤ (denom / 2) * (fhat x + A x hatu - phihat hatu) := by
      rw [mul_sub, mul_add]
      exact sub_le_sub_left hpenalty _

/-- With a convex dual feasible set, the weighted primal tangent bound uses
the dual average computed from the specified maximizing branch and samples. -/
theorem weightedLinearization_le_averagedArgmax
    [FiniteDimensional ℝ E1] [FiniteDimensional ℝ E2]
    (Q1 : Set E1) (Q2 : Set E2)
    (A : E1 →L[ℝ] StrongDual ℝ E2) (fhat : E1 → ℝ) (phihat d2 : E2 → ℝ) (μ σ2 : ℝ)
    (uμ : E1 → E2) (xSeq : ℕ → Q1) (N : ℕ)
    (hQ1_open : IsOpen Q1) (hQ1_convex : Convex ℝ Q1) (hQ2_convex : Convex ℝ Q2)
    (hfhat_convex : ConvexOn ℝ Q1 fhat) (hfhat_diff : DifferentiableOn ℝ fhat Q1)
    (hphihat_convex : ConvexOn ℝ Q2 phihat)
    (hμ : 0 < μ) (hσ2 : 0 < σ2) (hconv : StrongConvexOn Q2 σ2 d2)
    (hd2_nonneg : ∀ u ∈ Q2, 0 ≤ d2 u)
    (hmax : ∀ x, uμ x ∈ smoothedPrimalObjectiveArgmax A Q2 phihat d2 μ x) :
    let hatu : Q2 := averagedArgmax Q2 A phihat d2 μ uμ (fun i => xSeq i) N hQ2_convex hmax
    ∀ x ∈ Q1,
      (∑ i ∈ Finset.range (N + 1),
        ((i : ℝ) + 1) *
          (smoothedPrimalObjective A Q2 fhat phihat d2 μ (xSeq i : E1) +
            fderiv ℝ (smoothedPrimalObjective A Q2 fhat phihat d2 μ) (xSeq i : E1)
              (x - xSeq i))) ≤
        ((N : ℝ) + 1) * ((N : ℝ) + 2) / 2 * (fhat x + A x hatu - phihat hatu) :=
  weightedLinearization_le_of_argmax Q1 Q2 A fhat phihat d2 μ σ2 uμ xSeq N _
    (averagedArgmax_coe Q2 A phihat d2 μ uμ (fun i => xSeq i) N hQ2_convex hmax)
    hQ1_open hQ1_convex hfhat_convex hfhat_diff hphihat_convex hμ hσ2 hconv hd2_nonneg hmax

end ReasLib.Optimization.Duality
