/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Matrix.FrobeniusInner

/-!
# Frobenius inner product on real matrices

In Example 2.2, the real Frobenius pairing is transported from the inner product on
the nested finite-product ℓ² space of matrix rows. The Frobenius matrix scope provides
this pairing and its compatible real inner-product-space structure.
-/

open scoped Matrix.Norms.Frobenius

universe u v

/- vogel | Chap02.Example_2_2 | ComputationalMethodsInverseProblems_Vogel_2002.Chap02.Example_2_2.Instances -/
#check (@_root_.Matrix.frobeniusInner :
  ∀ {m : Type u} {n : Type v} [Fintype m] [Fintype n], Inner ℝ (Matrix m n ℝ))

#check (@_root_.Matrix.frobeniusInnerProductSpace :
  ∀ {m : Type u} {n : Type v} [Fintype m] [Fintype n], InnerProductSpace ℝ (Matrix m n ℝ))

namespace Matrix.Norms.Frobenius

/-- The real inner-product-space structure on finite matrices with the Frobenius norm. -/
public noncomputable abbrev frobeniusInnerProductSpace
    {m : Type u} {n : Type v} [Fintype m] [Fintype n] :
    InnerProductSpace ℝ (Matrix m n ℝ) :=
  _root_.Matrix.frobeniusInnerProductSpace

end Matrix.Norms.Frobenius
