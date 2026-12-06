/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.GCV
public import ReasLib.Analysis.InverseProblems.SpectralFilter.Basic

/-!
# Spectral trace in generalized cross-validation

The orthogonal spectral representation gives a finite weight sum for the trace
term in the generalized cross-validation denominator.
-/

open scoped BigOperators Matrix
universe u

/- Under the spectral representation from Lemma 7.5, the complementary trace
in the GCV denominator is the ambient dimension minus the sum of spectral weights. -/
#check (_root_.Matrix.trace_one_sub_eq_card_sub_sum_of_spectralRep :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    (Aα U : Matrix n n ℝ) (wα : ℝ → ℝ) (s : n → ℝ)
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hAα : Aα = U * Matrix.diagonal (fun i ↦ wα (s i ^ 2)) * U.transpose),
    Matrix.trace (1 - Aα) = (Fintype.card n : ℝ) - ∑ i, wα (s i ^ 2))

/- vogel | Chap07.Remark_7_4 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Remark_7_4
In (7.23), the GCV denominator is the square of the complementary trace
divided by the ambient dimension, with the normalization inside the square.
The spectral trace formula with `SpectralFilter.tsvd` identifies
`Matrix.trace Aα` with the retained terms at the inclusive threshold `α ≤ λ`.
The source leaves the count convention for `Matrix.trace (1 - Aα)` unresolved.
-/
#check (_root_.gcvValue_eq_of_spectralRep :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    (Aα U : Matrix n n ℝ) (wα : ℝ → ℝ) (s : n → ℝ)
    (d : EuclideanSpace ℝ n) (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hAα : Aα = U * Matrix.diagonal (fun i ↦ wα (s i ^ 2)) * U.transpose),
    gcvValue Aα d =
      predictiveRisk (regularizedResidual Aα d) /
        ((((Fintype.card n : ℝ) - ∑ i, wα (s i ^ 2)) / (Fintype.card n : ℝ)) ^ 2))

#check _root_.gcvValue
#check _root_.HasInfluenceMatrixSpectralRep.trace_eq_sum
#check _root_.SpectralFilter.tsvd
