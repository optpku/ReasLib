/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Fourier.Matrix

/-!
# Orthogonality of cyclic Fourier roots

The finite Fourier root sum over a full period gives the length at zero frequency
and vanishes at every nonzero frequency.
-/

open scoped BigOperators

/- vogel | Chap05.Exercise_5_4 | ComputationalMethodsInverseProblems_Vogel_2002.Chap05.Exercise_5_4
For `ω = Matrix.cyclicFourierRoot n = Complex.exp (-Complex.I * 2 * Real.pi / n)`,
the finite geometric sum `∑ j : Fin n, ω ^ ((j : ℕ) * (k : ℕ))` is `n` at the zero frequency
and `0` at every nonzero frequency. See `Matrix.cyclicFourierRoot_eq_exp` for the source formula
for `ω`. -/
#check (_root_.Matrix.cyclicFourierRoot_orthogonality :
  ∀ (n : ℕ) [NeZero n] (k : Fin n),
    ∑ j : Fin n, Matrix.cyclicFourierRoot n ^ ((j : ℕ) * (k : ℕ)) =
      if k = 0 then (n : ℂ) else 0)

/- The zero-frequency case of `Matrix.cyclicFourierRoot_orthogonality`. -/
#check (_root_.Matrix.cyclicFourierRoot_orthogonality_zero :
  ∀ (n : ℕ) [NeZero n],
    ∑ j : Fin n, Matrix.cyclicFourierRoot n ^ ((j : ℕ) * 0) = (n : ℂ))

/- The nonzero-frequency case of `Matrix.cyclicFourierRoot_orthogonality`. -/
#check (_root_.Matrix.cyclicFourierRoot_orthogonality_ne_zero :
  ∀ (n : ℕ) [NeZero n] (k : Fin n) (hk : k ≠ 0),
    ∑ j : Fin n, Matrix.cyclicFourierRoot n ^ ((j : ℕ) * (k : ℕ)) = 0)
