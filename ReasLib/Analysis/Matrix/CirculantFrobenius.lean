/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.CirculantFrobeniusReal
public import ReasLib.Analysis.Matrix.Frobenius

/-!
# Frobenius orthogonality of complexified circulant shifts

The complexifications of the real circulant right-shift powers are pairwise orthogonal,
with squared Frobenius norm equal to the matrix dimension.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 5.
-/

public section

open scoped Matrix.Norms.Frobenius

namespace Matrix

/-- The complexifications of the real right-shift powers indexed by `Fin n` are pairwise
orthogonal in the Frobenius inner product, and each has squared Frobenius norm `n`. -/
theorem inner_complexified_circulantRightShift_powers
    {n : ℕ} (j k : Fin n) :
    inner ℂ (((Matrix.circulantRightShift n : Matrix (Fin n) (Fin n) ℝ) ^ (j : ℕ)).map Complex.ofReal)
      (((Matrix.circulantRightShift n : Matrix (Fin n) (Fin n) ℝ) ^ (k : ℕ)).map Complex.ofReal) =
        if j = k then (n : ℂ) else 0 := by
  -- Transport the real singleton-generator pairing to the complex Frobenius inner product.
  rw [Matrix.circulantRightShift_pow_eq_circulant_single_one,
    Matrix.circulantRightShift_pow_eq_circulant_single_one, frobenius_inner_map_ofReal,
    Matrix.inner_circulant_single_circulant_single]
  by_cases h : j = k <;> simp [h]

end Matrix
