module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Matrix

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
