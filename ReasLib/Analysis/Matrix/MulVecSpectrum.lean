/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# Real spectrum of matrix-vector multiplication

A finite square matrix over an `RCLike` field and its matrix-vector
multiplication endomorphism have the same real spectrum. The proof
compares both real spectra with the preimages of their spectra over the
coefficient field.
-/

public section

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]

/-- A finite square matrix over an `RCLike` field and its multiplication endomorphism
`mulVecLin` have the same real spectrum. -/
lemma spectrum_real_mulVecLin [DecidableEq n] (A : Matrix n n 𝕜) :
    spectrum ℝ A.mulVecLin = spectrum ℝ A := by
  -- Compare the two real spectra through their preimages from the coefficient field.
  rw [← spectrum.preimage_algebraMap 𝕜 (a := A.mulVecLin),
    ← spectrum.preimage_algebraMap 𝕜 (a := A), ← toLin'_apply' A, spectrum_toLin']

end Matrix
