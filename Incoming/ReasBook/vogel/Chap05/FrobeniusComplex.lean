/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Matrix.ComplexFrobenius

/-!
# Complex Frobenius inner product

The rowwise ℓ² model, Frobenius pairing and inner product space on finite
complex matrices supply the structures used in Proposition 5.20.
-/

open scoped Matrix.Norms.Frobenius

universe u v

#check (_root_.Matrix.frobeniusToLpComplex :
  ∀ {m : Type u} {n : Type v} [Fintype m] [Fintype n], Matrix m n ℂ →
    WithLp 2 (m → WithLp 2 (n → ℂ)))

#check (_root_.Matrix.Norms.Frobenius.frobeniusInnerComplex :
  ∀ {m : Type u} {n : Type v} [Fintype m] [Fintype n], Inner ℂ (Matrix m n ℂ))

/- vogel | Chap05.FrobeniusComplex | ComputationalMethodsInverseProblems_Vogel_2002.Chap05.FrobeniusComplex
   The complex Frobenius inner product space used in Proposition 5.20. -/
#check (_root_.Matrix.Norms.Frobenius.frobeniusInnerProductSpaceComplex :
  ∀ {m : Type u} {n : Type v} [Fintype m] [Fintype n], InnerProductSpace ℂ (Matrix m n ℂ))
