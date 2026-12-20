/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.CentralLimitTheorem
public import ReasLib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Moments.CovarianceBilin
import Mathlib.Tactic.FunProp
import ReasLib.MeasureTheory.Measure.CharacteristicFunction.Convergence
public import ReasLib.MeasureTheory.Measure.Measurability

/-!
# The multivariate central limit theorem

For one-based i.i.d. square-integrable random vectors with mean zero, the laws
of their partial sums divided by the square root of the number of terms
converge weakly to the centered Gaussian with the common covariance matrix
`C`. A projection in direction `v` has variance `vᵀ C v`. Applying the scalar
central limit theorem to these projections gives the characteristic-function
limit used in Lévy's continuity theorem.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 15.
-/

public section

open Filter MeasureTheory
open scoped BigOperators Topology RealInnerProductSpace

namespace ProbabilityTheory

universe u

noncomputable section

variable {Ω : Type u} [MeasurableSpace Ω] {d : ℕ}

/-- For a square-integrable random vector `X 1` with coordinate covariance matrix `C`,
the variance of the scalar projection `ω ↦ ⟪v, X 1 ω⟫` is the quadratic form `vᵀ C v`. -/
private theorem scalarProjectionVariance_eq {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (C : Matrix (Fin d) (Fin d) ℝ)
    (hX_meas : AEMeasurable (X 1) P)
    (hX_memLp : MemLp (X 1) 2 P)
    (hX_cov : ∀ i j : Fin d, cov[fun ω ↦ X 1 ω i, fun ω ↦ X 1 ω j; P] = C i j)
    (v : EuclideanSpace ℝ (Fin d)) :
    Var[fun ω ↦ ⟪v, X 1 ω⟫; P] = dotProduct v (Matrix.mulVec C v) := by
  have hcoord : ∀ i : Fin d, MemLp (fun ω ↦ X 1 ω i) 2 P := fun i ↦ hX_memLp.eval_piLp i
  have hmap_memLp : MemLp id 2 (P.map (X 1)) := by
    simpa using (memLp_map_measure_iff aestronglyMeasurable_id hX_meas).2 hX_memLp
  have hvar_map :
      Var[fun ω ↦ ⟪v, X 1 ω⟫; P] = Var[fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪v, x⟫; P.map (X 1)] := by
    exact (variance_map (X := fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪v, x⟫) (μ := P) (Y := X 1)
      (aemeasurable_id.const_inner) hX_meas).symm
  -- Proof comment: move to the pushforward law of `X 1`, identify the variance with the
  -- covariance bilinear form, and then evaluate that form using the coordinate covariance data.
  calc
    Var[fun ω ↦ ⟪v, X 1 ω⟫; P]
        = Var[fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪v, x⟫; P.map (X 1)] := hvar_map
    _ = covarianceBilin (P.map (X 1)) v v := by
      rw [← covarianceBilin_self hmap_memLp]
    _ = ∑ i, ∑ j, v i * v j * cov[fun ω ↦ X 1 ω i, fun ω ↦ X 1 ω j; P] := by
      simpa using covarianceBilin_apply_pi (μ := P) (X := fun i ω ↦ X 1 ω i) hcoord v v
    _ = ∑ i, ∑ j, v i * v j * C i j := by
      simp_rw [hX_cov]
    _ = dotProduct v (Matrix.mulVec C v) := by
      simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_left_comm, mul_comm]

-- Apply the scalar CLT to each projection and identify its limiting variance using `C`.
-- Evaluate the projected characteristic functions at frequency one and apply Lévy's theorem.
/-- The multivariate central limit theorem for i.i.d. vectors in `ℝ^d`. If `X 1` is
square-integrable with mean zero and coordinate covariance matrix `C`, the laws under `P` of
`(√n)⁻¹ • (X 1 + ⋯ + X n)` converge weakly to the multivariate Gaussian law with mean zero
and covariance matrix `C`. -/
theorem normalizedSumLaw_tendsto_multivariateGaussian (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (C : Matrix (Fin d) (Fin d) ℝ)
    (hX_indep : iIndepFun (fun n ↦ X (n + 1)) P)
    (hX_ident : ∀ n, IdentDistrib (X (n + 1)) (X 1) P P)
    (hX_memLp : MemLp (X 1) 2 P)
    (hX_mean : ∫ ω, X 1 ω ∂P = 0)
    (hX_cov : ∀ i j : Fin d, cov[fun ω ↦ X 1 ω i, fun ω ↦ X 1 ω j; P] = C i j) :
    Tendsto
      (fun n : ℕ ↦
        ProbabilityMeasure.mapAEMeasurable ⟨P, inferInstance⟩
          (show AEMeasurable
              (fun ω ↦ (Real.sqrt (n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, X (k + 1) ω) P from
            (Finset.aemeasurable_fun_sum (Finset.range n) fun k _ ↦
              (hX_ident k).aemeasurable_fst).const_smul ((Real.sqrt (n : ℝ))⁻¹ : ℝ)))
      atTop
      (𝓝 ⟨multivariateGaussian 0 C, inferInstance⟩) := by
  -- Identical distribution gives almost-everywhere measurability of the summands.
  -- Finite sums and multiplication by a constant preserve it.
  have hsum_meas (n : ℕ) :
      AEMeasurable (fun ω ↦ (Real.sqrt (n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, X (k + 1) ω) P :=
    (Finset.aemeasurable_fun_sum (Finset.range n) fun k _ ↦
      (hX_ident k).aemeasurable_fst).const_smul ((Real.sqrt (n : ℝ))⁻¹ : ℝ)
  let μs : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := fun n ↦
    ProbabilityMeasure.mapAEMeasurable ⟨P, inferInstance⟩
      (show AEMeasurable
          (fun ω ↦ (Real.sqrt (n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, X (k + 1) ω) P from
        hsum_meas n)
  let μlim : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
    ⟨multivariateGaussian 0 C, inferInstance⟩
  -- Covariance symmetry and nonnegativity of variances give positive semidefiniteness
  -- of the coordinate covariance matrix.
  have hmatrix : covarianceMatrix P (X 1) = C := by
    ext i j
    rw [covarianceMatrix_apply, hX_cov i j]
  have hC_posSemidef : C.PosSemidef := by
    rw [← hmatrix]
    exact covarianceMatrix_posSemidef (fun i ↦ hX_memLp.eval_piLp i)
  have hprojLaw :
      ∀ v : EuclideanSpace ℝ (Fin d), Tendsto (fun n ↦ (μs n).innerLaw v) atTop
        (𝓝
          ((⟨gaussianReal 0
              (Real.toNNReal (dotProduct v (Matrix.mulVec C v))), inferInstance⟩ :
            ProbabilityMeasure ℝ))) := by
    intro v
    have hproj_memLp : MemLp (fun ω ↦ ⟪v, X 1 ω⟫) 2 P := hX_memLp.const_inner v
    have hproj_mean : ∫ ω, ⟪v, X 1 ω⟫ ∂P = 0 := by
      -- Proof comment: the mean of every scalar projection is the inner product against the
      -- vector mean, which is zero by hypothesis.
      rw [integral_inner (hX_memLp.integrable one_le_two), hX_mean]
      simp
    have hproj_indep : iIndepFun (fun n ↦ fun ω ↦ ⟪v, X (n + 1) ω⟫) P :=
      hX_indep.comp (fun _ x ↦ ⟪v, x⟫) (by intro n; fun_prop)
    have hproj_ident :
        ∀ n, IdentDistrib (fun ω ↦ ⟪v, X (n + 1) ω⟫) (fun ω ↦ ⟪v, X 1 ω⟫) P P := by
      intro n
      exact (hX_ident n).comp (u := fun x ↦ ⟪v, x⟫) (by fun_prop)
    have hclt :
        TendstoInDistribution
          (fun (n : ℕ) ω ↦
            (Real.sqrt (n : ℝ))⁻¹ *
              (∑ k ∈ Finset.range n, ⟪v, X (k + 1) ω⟫ - n * P[fun ω ↦ ⟪v, X 1 ω⟫]))
          atTop id (fun _ ↦ P)
          (gaussianReal 0 (Var[fun ω ↦ ⟪v, X 1 ω⟫; P].toNNReal)) := by
      -- Proof comment: this is the one-dimensional CLT applied to the projected i.i.d. sequence.
      exact
        ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub
          (P := P) (P' := gaussianReal 0 (Var[fun ω ↦ ⟪v, X 1 ω⟫; P].toNNReal))
          (X := fun n ω ↦ ⟪v, X (n + 1) ω⟫) (Y := id) HasLaw.id
          hproj_memLp hproj_indep hproj_ident
    have hclt' :
        TendstoInDistribution
          (fun (n : ℕ) ω ↦ ⟪v, (Real.sqrt (n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, X (k + 1) ω⟫)
          atTop id (fun _ ↦ P)
          (gaussianReal 0 (Var[fun ω ↦ ⟪v, X 1 ω⟫; P].toNNReal)) := by
      -- Proof comment: rewrite the scalar CLT surface back into the inner product of the
      -- vector-valued normalized sum.
      refine TendstoInDistribution.congr (fun n ↦ ?_) (by simp) hclt
      filter_upwards with ω
      have hsum :
          ⟪v, (Real.sqrt (n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, X (k + 1) ω⟫ =
            (Real.sqrt (n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, ⟪v, X (k + 1) ω⟫ := by
        rw [real_inner_smul_right, inner_sum]
      calc
        (Real.sqrt (n : ℝ))⁻¹ *
            (∑ k ∈ Finset.range n, ⟪v, X (k + 1) ω⟫ - n * P[fun ω ↦ ⟪v, X 1 ω⟫])
            = (Real.sqrt (n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, ⟪v, X (k + 1) ω⟫ := by
                rw [hproj_mean, mul_zero, sub_zero]
        _ = ⟪v, (Real.sqrt (n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, X (k + 1) ω⟫ := by
              rw [← hsum]
    have hproj_eq :
        (fun (n : ℕ) ↦ (μs n).innerLaw v) =
          fun (n : ℕ) ↦
            ProbabilityMeasure.mapAEMeasurable ⟨P, inferInstance⟩
              (show AEMeasurable
                  (fun ω ↦ ⟪v, (Real.sqrt (n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, X (k + 1) ω⟫) P
                from
                  (hsum_meas n).const_inner (c := v)) := by
      -- Proof comment: scalar projection of a pushforward law is the pushforward law of the
      -- scalar-projected random variable.
      funext n
      apply ProbabilityMeasure.toMeasure_injective
      ext s hs
      let f : Ω → EuclideanSpace ℝ (Fin d) :=
        fun ω ↦ (Real.sqrt (n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, X (k + 1) ω
      have hf : AEMeasurable f P := hsum_meas n
      have hg : AEMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪v, x⟫) (Measure.map f P) :=
        aemeasurable_id.const_inner
      -- Proof comment: unfold both pushforwards to the underlying measures and apply the
      -- measure-level composition formula.
      change (Measure.map (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪v, x⟫) (Measure.map f P)) s =
        (Measure.map (fun ω ↦ ⟪v, f ω⟫) P) s
      rw [Measure.map_apply_of_aemeasurable hg hs, Measure.map_apply₀ hf (hg.nullMeasurable hs)]
      change P (f ⁻¹' ((fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪v, x⟫) ⁻¹' s)) =
        (Measure.map ((fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪v, x⟫) ∘ f) P) s
      rw [Measure.map_apply_of_aemeasurable (hg.comp_aemeasurable hf) hs]
      rfl
    rw [hproj_eq]
    have hlimitVariance :
        Var[fun ω ↦ ⟪v, X 1 ω⟫; P].toNNReal =
          Real.toNNReal (dotProduct v (Matrix.mulVec C v)) := by
      rw [scalarProjectionVariance_eq (X := X) (C := C) (hX_ident 0).aemeasurable_fst
        hX_memLp hX_cov]
    let G := gaussianReal 0 (Var[fun ω ↦ ⟪v, X 1 ω⟫; P].toNNReal)
    let scalarLimit : ProbabilityMeasure ℝ := ⟨G, inferInstanceAs (IsProbabilityMeasure
      (gaussianReal 0 (Var[fun ω ↦ ⟪v, X 1 ω⟫; P].toNNReal)))⟩
    have hlimit :
        (⟨G.map id, Measure.isProbabilityMeasure_map hclt'.aemeasurable_limit⟩ :
          ProbabilityMeasure ℝ) = scalarLimit := by
      apply ProbabilityMeasure.toMeasure_injective
      change G.map id = G
      rw [Measure.map_id]
    rw [← hlimitVariance]
    change Tendsto _ atTop (𝓝 scalarLimit)
    rw [← hlimit]
    exact hclt'.tendsto
  have hlimitProj :
      ∀ v : EuclideanSpace ℝ (Fin d),
        μlim.innerLaw v =
          ((⟨gaussianReal 0
              (Real.toNNReal (dotProduct v (Matrix.mulVec C v))), inferInstance⟩ :
            ProbabilityMeasure ℝ)) := by
    intro v
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.innerLaw, ProbabilityMeasure.toMeasure_map]
    change (multivariateGaussian 0 C).map
        (InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ (Fin d)) v) =
      gaussianReal 0 (Real.toNNReal (dotProduct v (Matrix.mulVec C v)))
    simpa only [inner_zero_right] using
      map_toDualMap_multivariateGaussian (μ := 0) hC_posSemidef v
  have hprojLaw_limit :
      ∀ v : EuclideanSpace ℝ (Fin d),
        Tendsto (fun n ↦ (μs n).innerLaw v) atTop
          (𝓝 (μlim.innerLaw v)) := by
    intro v
    rw [hlimitProj v]
    exact hprojLaw v
  have hchar :
      ∀ t : EuclideanSpace ℝ (Fin d),
        Tendsto (fun n ↦ charFun (μs n) t) atTop
          (𝓝 (charFun (μlim : Measure (EuclideanSpace ℝ (Fin d))) t)) := by
    intro t
    -- At frequency one, each projected characteristic function gives the vector value at `t`.
    simpa only [charFun_innerLaw, one_smul] using
      (ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 (hprojLaw_limit t)) (1 : ℝ)
  -- Proof comment: Lévy's continuity theorem on `ℝ^d` identifies the weak limit from the
  -- pointwise characteristic-function convergence.
  have hμs : Tendsto μs atTop (𝓝 μlim) :=
    ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 hchar
  simpa [μs, μlim] using hμs

end

end ProbabilityTheory
