/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Probability.Likelihood.Poisson
public import ReasLib.Analysis.Calculus.Gradient.Euclidean
public import ReasLib.Optimization.Algorithms.RichardsonLucy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring

/-!
# Gradient of the Poisson negative log-likelihood

When every predicted count `(K f)ᵢ` is positive, the Fréchet derivative is a sum of the
forward coordinate maps weighted by `1 - dᵢ / (K f)ᵢ`. Each gradient coordinate is the
corresponding column sum of `K` minus the sum weighted by the observed-to-predicted count
ratios. On the likelihood constraint set, equality of the predicted and observed totals
makes the inner product of the gradient with `f` vanish.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 9.
-/

public section

noncomputable section

open scoped BigOperators

namespace PoissonInverse

/-- At a point with strictly positive forward coordinates, the Fréchet derivative of
the Poisson negative log-likelihood is the sum of the linear forward coordinate maps
scaled by `1 - d i / Matrix.mulVec K f i`. -/
theorem hasFDerivAt_negLogLikelihood
    {m n : ℕ}
    (K : Matrix (Fin m) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n))
    (hforward : ∀ i : Fin m, 0 < Matrix.mulVec K f i) :
    HasFDerivAt
      (negLogLikelihood K d)
      (∑ i : Fin m,
        (1 - d i / Matrix.mulVec K f i) •
          ((EuclideanSpace.proj i).comp (Matrix.toEuclideanLin K).toContinuousLinearMap))
      f := by
  -- Differentiate each forward coordinate term, then sum the resulting linear maps.
  let coordCLM : Fin m → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fun i ↦ (EuclideanSpace.proj i).comp (Matrix.toEuclideanLin K).toContinuousLinearMap
  let arg : Fin m → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i x ↦ coordCLM i x
  let coeff : Fin m → ℝ :=
    fun i ↦ 1 - d i / Matrix.mulVec K f i
  have harg :
      ∀ i : Fin m, HasFDerivAt (arg i) (coordCLM i) f := by
    intro i
    simpa [arg] using (coordCLM i).hasFDerivAt
  have hterm :
      ∀ i : Fin m,
        HasFDerivAt
          (fun x : EuclideanSpace ℝ (Fin n) ↦ arg i x - d i * Real.log (arg i x))
          (coeff i • coordCLM i)
          f := by
    intro i
    have hlog :
        HasFDerivAt
          (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.log (arg i x))
          ((arg i f)⁻¹ • coordCLM i)
          f := by
      have hargf : arg i f = Matrix.mulVec K f i := by
        simp [arg, coordCLM, EuclideanSpace.proj]
      exact (harg i).log (by simpa [hargf] using (hforward i).ne')
    have hscaled :
        HasFDerivAt
          (fun x : EuclideanSpace ℝ (Fin n) ↦ d i * Real.log (arg i x))
          (d i • ((arg i f)⁻¹ • coordCLM i))
          f := by
      simpa using hlog.const_mul (d i)
    have hsub :
        HasFDerivAt
          (fun x : EuclideanSpace ℝ (Fin n) ↦ arg i x - d i * Real.log (arg i x))
          (coordCLM i - d i • ((arg i f)⁻¹ • coordCLM i))
          f :=
      (harg i).sub hscaled
    have hderiv :
        coordCLM i - d i • ((arg i f)⁻¹ • coordCLM i) = coeff i • coordCLM i := by
      ext x
      have hargf : arg i f = Matrix.mulVec K f i := by
        simp [arg, coordCLM, EuclideanSpace.proj]
      rw [hargf]
      simp [coeff, smul_eq_mul, sub_eq_add_neg]
      ring
    simpa [hderiv] using hsub
  have hsum :
      HasFDerivAt
        (fun x : EuclideanSpace ℝ (Fin n) ↦
          ∑ i : Fin m, (arg i x - d i * Real.log (arg i x)))
        (∑ i : Fin m, coeff i • coordCLM i)
        f := by
    exact HasFDerivAt.fun_sum fun i _ ↦ hterm i
  refine hsum.congr_of_eventuallyEq ?_
  exact Filter.Eventually.of_forall fun x => by
    rw [negLogLikelihood_def]
    simp [arg, coordCLM, EuclideanSpace.proj, Finset.sum_sub_distrib]

/-- At a point with strictly positive forward coordinates, the `j`-th coordinate of the
Poisson negative log-likelihood gradient equals the `j`-th column sum of `K` minus
the sum of the column entries weighted by the data-to-prediction ratios. -/
theorem gradient_negLogLikelihood_apply
    {m n : ℕ}
    (K : Matrix (Fin m) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n))
    (hforward : ∀ i : Fin m, 0 < Matrix.mulVec K f i)
    (j : Fin n) :
    gradient (negLogLikelihood K d) f j =
      RichardsonLucy.columnSum K j -
        ∑ i : Fin m, K i j * (d i / Matrix.mulVec K f i) := by
  -- Evaluate the Fréchet derivative on the `j`-th basis vector and simplify.
  rw [gradient_apply_eq_fderiv_single]
  have hderiv := (hasFDerivAt_negLogLikelihood K d f hforward).fderiv
  rw [hderiv]
  have happly :
      (∑ i : Fin m,
          (1 - d i / Matrix.mulVec K f i) •
            ((EuclideanSpace.proj i).comp (Matrix.toEuclideanLin K).toContinuousLinearMap))
        (EuclideanSpace.single j (1 : ℝ))
        =
      ∑ i : Fin m,
        (1 - d i / Matrix.mulVec K f i) *
          Matrix.toEuclideanLin K (EuclideanSpace.single j (1 : ℝ)) i := by
    simp [sum_apply, smul_apply, EuclideanSpace.proj]
  rw [happly]
  calc
    ∑ i : Fin m,
        (1 - d i / Matrix.mulVec K f i) *
          Matrix.toEuclideanLin K (EuclideanSpace.single j (1 : ℝ)) i
        =
      ∑ i : Fin m, (1 - d i / Matrix.mulVec K f i) * K i j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hsingle :
              Matrix.toEuclideanLin K (EuclideanSpace.single j (1 : ℝ)) i = K i j := by
            simpa using
              congrArg (fun v : Fin m → ℝ ↦ v i)
                (Matrix.ofLp_toEuclideanLin_apply K (EuclideanSpace.single j (1 : ℝ)))
          rw [hsingle]
    _ =
      ∑ i : Fin m, K i j - ∑ i : Fin m, K i j * (d i / Matrix.mulVec K f i) := by
          calc
            ∑ i : Fin m, (1 - d i / Matrix.mulVec K f i) * K i j
                = ∑ i : Fin m, (K i j - K i j * (d i / Matrix.mulVec K f i)) := by
                    refine Finset.sum_congr rfl fun i _ ↦ ?_
                    ring
            _ = ∑ i : Fin m, K i j - ∑ i : Fin m, K i j * (d i / Matrix.mulVec K f i) := by
                    rw [Finset.sum_sub_distrib]
    _ =
      RichardsonLucy.columnSum K j -
        ∑ i : Fin m, K i j * (d i / Matrix.mulVec K f i) := by
          have hcol :
              RichardsonLucy.columnSum K j = ∑ i : Fin m, K i j := by
            simpa [Matrix.mulVec, dotProduct] using
              congrArg (fun g : Fin n → ℝ ↦ g j)
                (RichardsonLucy.columnSum_eq_mulVec_transpose_one K)
          rw [hcol]

/-- On the Poisson log-likelihood constraint set, the sum of the products of the
point coordinates and the corresponding negative log-likelihood gradient coordinates is zero. -/
theorem sum_mul_gradient_negLogLikelihood_eq_zero
    {m n : ℕ}
    (K : Matrix (Fin m) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n))
    (hf_mem : f ∈ logLikelihoodConstraintSet K d) :
    ∑ j : Fin n, f j * gradient (negLogLikelihood K d) f j = 0 := by
  -- Sum the coordinate formula in both index orders and use the mass constraint.
  obtain ⟨_, hforward, hmass⟩ := (mem_logLikelihoodConstraintSet K d f).mp hf_mem
  let ratio : Fin m → ℝ := fun i ↦ d i / Matrix.mulVec K f i
  have hcol (j : Fin n) :
      RichardsonLucy.columnSum K j = ∑ i : Fin m, K i j := by
    simpa [Matrix.mulVec, dotProduct] using
      congrArg (fun g : Fin n → ℝ ↦ g j)
        (RichardsonLucy.columnSum_eq_mulVec_transpose_one K)
  have hsumColumn :
      ∑ j : Fin n, f j * RichardsonLucy.columnSum K j =
        ∑ i : Fin m, Matrix.mulVec K f i := by
    calc
      ∑ j : Fin n, f j * RichardsonLucy.columnSum K j
          = ∑ j : Fin n, f j * ∑ i : Fin m, K i j := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hcol]
      _ = ∑ j : Fin n, ∑ i : Fin m, f j * K i j := by
            simp_rw [Finset.mul_sum]
      _ = ∑ i : Fin m, ∑ j : Fin n, f j * K i j := by
            rw [Finset.sum_comm]
      _ = ∑ i : Fin m, Matrix.mulVec K f i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [Matrix.mulVec, dotProduct, mul_comm]
  have hsumRatio :
      ∑ j : Fin n, f j * ∑ i : Fin m, K i j * ratio i = ∑ i : Fin m, d i := by
    calc
      ∑ j : Fin n, f j * ∑ i : Fin m, K i j * ratio i
          = ∑ j : Fin n, ∑ i : Fin m, f j * (K i j * ratio i) := by
              simp_rw [Finset.mul_sum]
      _ = ∑ i : Fin m, ∑ j : Fin n, f j * (K i j * ratio i) := by
            rw [Finset.sum_comm]
      _ = ∑ i : Fin m, ratio i * ∑ j : Fin n, K i j * f j := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simpa [mul_assoc, mul_left_comm, mul_comm] using
              (Finset.mul_sum (s := Finset.univ) (a := ratio i) (f := fun j ↦ K i j * f j)).symm
      _ = ∑ i : Fin m, ratio i * Matrix.mulVec K f i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [Matrix.mulVec, dotProduct]
      _ = ∑ i : Fin m, d i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hne : Matrix.mulVec K f i ≠ 0 := (hforward i).ne'
            simp [ratio, div_eq_mul_inv, hne]
  calc
    ∑ j : Fin n, f j * gradient (negLogLikelihood K d) f j
        = ∑ j : Fin n,
            (f j * RichardsonLucy.columnSum K j -
              f j * ∑ i : Fin m, K i j * ratio i) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [gradient_negLogLikelihood_apply K d f hforward j]
              simp [ratio]
              ring
    _ = (∑ j : Fin n, f j * RichardsonLucy.columnSum K j) -
          ∑ j : Fin n, f j * ∑ i : Fin m, K i j * ratio i := by
            rw [Finset.sum_sub_distrib]
    _ = ∑ i : Fin m, Matrix.mulVec K f i - ∑ i : Fin m, d i := by
            rw [hsumColumn, hsumRatio]
    _ = 0 := by
            rw [hmass, sub_self]

end PoissonInverse
