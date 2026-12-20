/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Matrix.Mul
public import ReasLib.Optimization.MixedInteger

/-! Supported floor bounds for coefficients and evaluations of mixed-integer Chvátal cuts. -/

open scoped Matrix

public section

namespace Chvatal

variable {m n : ℕ}

/-- If `c` is integral on `I`, vanishes outside `I`, and is bounded above by `a`, then
`c` is bounded above by the floor of `a` on `I` extended by zero outside `I`. -/
theorem coeff_le_supportedFloor
    (I : Finset (Fin n))
    (c a : Fin n → ℝ)
    (hcoeff : IsMixedIntegerCoefficient I c)
    (hle : c ≤ a) :
    c ≤ fun j ↦ if j ∈ I then ((⌊a j⌋ : ℤ) : ℝ) else 0 := by
  intro j
  by_cases hj : j ∈ I
  · obtain ⟨z, hz⟩ := hcoeff.exists_int hj
    have hzle : (z : ℝ) ≤ a j := by
      rw [← hz]
      exact hle j
    have hzfloor : z ≤ ⌊a j⌋ := Int.le_floor.mpr hzle
    have hpoint : c j ≤ ((⌊a j⌋ : ℤ) : ℝ) := by
      rw [hz]
      exact_mod_cast hzfloor
    simpa [hj] using hpoint
  · simp [hj, hcoeff.eq_zero_of_not_mem hj]

variable (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (I : Finset (Fin n))

/-- Subtracting nonnegative slack `v` from the row product `u ᵥ* A` yields a vector bounded
by the floors of that row product on `I`, extended by zero outside `I`, provided the subtracted
vector is integral on `I` and vanishes outside `I`. -/
theorem subtractedCoeff_le_supportedFloor
    (u : Fin m → ℝ)
    (v : Fin n → ℝ)
    (hv : ∀ j : Fin n, 0 ≤ v j)
    (hcoeff : IsMixedIntegerCoefficient I ((u ᵥ* A) - v)) :
    ((u ᵥ* A) - v) ≤ fun j ↦ if j ∈ I then ((⌊(u ᵥ* A) j⌋ : ℤ) : ℝ) else 0 := by
  apply coeff_le_supportedFloor I _ _ hcoeff
  intro j
  exact sub_le_self ((u ᵥ* A) j) (hv j)

/-- The dot product of `x` with the floors of `u ᵥ* A` extended by zero outside `I`
is the sum over `I` of the floor coefficients times the corresponding coordinates of `x`. -/
theorem supportedFloor_dotProduct
    (u : Fin m → ℝ)
    (x : Fin n → ℝ) :
    (fun j ↦ if j ∈ I then ((⌊(u ᵥ* A) j⌋ : ℤ) : ℝ) else 0) ⬝ᵥ x =
      Finset.sum I (fun j ↦ ((⌊(u ᵥ* A) j⌋ : ℤ) : ℝ) * x j) := by
  classical
  simp [dotProduct, Finset.sum_ite_mem]

/-- For a nonnegative point `x`, the floor sum over `I` bounds the dot product of `x`
with the slack-subtracted row product. The slack `v` is nonnegative, and the subtracted coefficient
vector is integral on `I` and zero elsewhere. -/
theorem subtractedCoeff_dotProduct_le_floorSum
    (u : Fin m → ℝ)
    (v : Fin n → ℝ)
    {x : Fin n → ℝ}
    (hv : ∀ j : Fin n, 0 ≤ v j)
    (hcoeff : IsMixedIntegerCoefficient I ((u ᵥ* A) - v))
    (hx_nonneg : 0 ≤ x) :
    ((u ᵥ* A) - v) ⬝ᵥ x ≤
      Finset.sum I (fun j ↦ ((⌊(u ᵥ* A) j⌋ : ℤ) : ℝ) * x j) := by
  -- Monotonicity of the dot product on the nonnegative orthant reduces the claim to the
  -- supported floor vector, whose dot product is the required floor sum.
  calc
    ((u ᵥ* A) - v) ⬝ᵥ x
        ≤ (fun j ↦ if j ∈ I then ((⌊(u ᵥ* A) j⌋ : ℤ) : ℝ) else 0) ⬝ᵥ x :=
          dotProduct_le_dotProduct_of_nonneg_right
            (subtractedCoeff_le_supportedFloor A I u v hv hcoeff)
            hx_nonneg
    _ = Finset.sum I (fun j ↦ ((⌊(u ᵥ* A) j⌋ : ℤ) : ℝ) * x j) :=
      supportedFloor_dotProduct A I u x

/-- For a nonnegative point `x` integral on `I`, suppose the floor sum over `I` is at most
`⌊u ⬝ᵥ b⌋`. Then the slack-subtracted Chvátal inequality has the same upper bound, provided the
slack `v` is nonnegative and the subtracted coefficient vector is integral on `I` and zero
elsewhere. The comparison uses only the nonnegativity of `x`. -/
theorem cut_le_of_floorForm
    (u : Fin m → ℝ)
    (v : Fin n → ℝ)
    {x : Fin n → ℝ}
    (hv : ∀ j : Fin n, 0 ≤ v j)
    (hcoeff : IsMixedIntegerCoefficient I ((u ᵥ* A) - v))
    (hx_nonneg : 0 ≤ x)
    (hx_int : ∀ j ∈ I, ∃ z : ℤ, x j = (z : ℝ))
    (hfloor :
      Finset.sum I (fun j ↦ ((⌊(u ᵥ* A) j⌋ : ℤ) : ℝ) * x j) ≤ ((⌊u ⬝ᵥ b⌋ : ℤ) : ℝ)) :
    ((u ᵥ* A) - v) ⬝ᵥ x ≤ ((⌊u ⬝ᵥ b⌋ : ℤ) : ℝ) := by
  let _ := hx_int
  exact (subtractedCoeff_dotProduct_le_floorSum A I u v hv hcoeff hx_nonneg).trans hfloor

end Chvatal
