/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.SpectralRepresentation.Basic

/-!
# Influence and reconstruction matrix representations

These checks record the orthogonality conditions and matrix formulas for
the influence and reconstruction representations in Vogel's Chapter 7.
-/

open scoped Matrix

universe u

#check (@_root_.HasInfluenceMatrixSpectralRep :
  ∀ {n : Type u} [Fintype n] [DecidableEq n],
    (A U : Matrix n n ℝ) → (w : ℝ → ℝ) → (s : n → ℝ) → Prop)

#check (@_root_.HasInfluenceMatrixSpectralRep.ofOrthogonalEq :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    {U A : Matrix n n ℝ} {w : ℝ → ℝ} {s : n → ℝ},
    U ∈ Matrix.orthogonalGroup n ℝ →
    A = U * Matrix.diagonal (fun i ↦ w (s i ^ 2)) * Uᵀ →
    _root_.HasInfluenceMatrixSpectralRep A U w s)

/- vogel | Chap07.Lemma_7_5 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Lemma_7_5.SpectralRepresentation
In (7.39), the orthogonal basis `U` diagonalizes the influence matrix with
weights `w (s i ^ 2)`. The reconstruction formula (7.36) uses orthogonal
factors `V` and `U` with weights `w (s i ^ 2) / s i` and the convention
`w 0 = 0`.
-/
#check (@_root_.HasInfluenceMatrixSpectralRep.iff :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    (A U : Matrix n n ℝ) (w : ℝ → ℝ) (s : n → ℝ),
    _root_.HasInfluenceMatrixSpectralRep A U w s ↔
      U ∈ Matrix.orthogonalGroup n ℝ ∧
        A = U * Matrix.diagonal (fun i ↦ w (s i ^ 2)) * Uᵀ)

#check (@_root_.HasReconstructionSpectralRep :
  ∀ {n : Type u} [Fintype n] [DecidableEq n],
    (R U V : Matrix n n ℝ) → (w : ℝ → ℝ) → (s : n → ℝ) → Prop)

#check (@_root_.HasReconstructionSpectralRep.ofOrthogonalEq :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    {w : ℝ → ℝ} {U V R : Matrix n n ℝ} {s : n → ℝ},
    w 0 = 0 →
    U ∈ Matrix.orthogonalGroup n ℝ →
    V ∈ Matrix.orthogonalGroup n ℝ →
    R = V * Matrix.diagonal (fun i ↦ w (s i ^ 2) / s i) * Uᵀ →
    _root_.HasReconstructionSpectralRep R U V w s)

#check (@_root_.HasReconstructionSpectralRep.iff :
  ∀ {n : Type u} [Fintype n] [DecidableEq n]
    (R U V : Matrix n n ℝ) (w : ℝ → ℝ) (s : n → ℝ),
    _root_.HasReconstructionSpectralRep R U V w s ↔
      w 0 = 0 ∧
        U ∈ Matrix.orthogonalGroup n ℝ ∧
          V ∈ Matrix.orthogonalGroup n ℝ ∧
            R = V * Matrix.diagonal (fun i ↦ w (s i ^ 2) / s i) * Uᵀ)
