/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # Diagonal action and powers of the resolvent -/

namespace DifferentialGeometry.Analysis.Spectral

protected theorem Internal.one_add_pow_mul_resolvent_pow_cancel
    (r lambda x : ℝ) (k : ℕ) (h : r * (1 + lambda) = 1) :
    (1 + lambda) ^ k * x * r ^ k = x := by
  have hpow : (1 + lambda) ^ k * r ^ k = 1 := by
    rw [← mul_pow, mul_comm, h, one_pow]
  calc
    (1 + lambda) ^ k * x * r ^ k =
        ((1 + lambda) ^ k * r ^ k) * x := mul_right_comm _ _ _
    _ = x := by rw [hpow, one_mul]

protected theorem Internal.map_eq_of_hilbertBasis_diagonal
    {ι X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (b : HilbertBasis ι ℝ X) (T : X →L[ℝ] X) (d : ι → ℝ) (u v : X)
    (hbasis : ∀ i, T (b i) = d i • b i)
    (hcoeff : ∀ i, (b.repr v) i * d i = (b.repr u) i) :
    T v = u := by
  have hmap : HasSum (fun i => (b.repr v) i • T (b i)) (T v) := by
    simpa only [map_smul] using (b.hasSum_repr v).mapL T
  have hsummand : (fun i => (b.repr v) i • T (b i)) =
      fun i => (b.repr u) i • b i := by
    funext i
    rw [hbasis i, smul_smul, hcoeff i]
  rw [hsummand] at hmap
  exact HasSum.unique hmap (b.hasSum_repr u)

end DifferentialGeometry.Analysis.Spectral
