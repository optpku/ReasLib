/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Sublinear

/-!
# Integer scaling of subadditive functions

For a real-valued subadditive function on a finite real coordinate space
with `g 0 = 0`, repeated subadditivity gives `g (n • r) ≤ n * g r`
for every natural number `n` viewed as a real scalar. The same bound is
stated for nonnegative integers and for real scalars known to be integral.
-/

public section

namespace Function.Subadditive

variable {m : ℕ}

/-- For a subadditive function `g` with `g 0 = 0`, its value on a natural multiple
of a vector is at most that multiple of its value on the vector. -/
theorem le_natCast_smul
    (g : (Fin m → ℝ) → ℝ)
    (hg_zero : g 0 = 0)
    (hg_subadditive : g.Subadditive)
    (r : Fin m → ℝ) :
    ∀ n : ℕ, g ((n : ℝ) • r) ≤ (n : ℝ) * g r
  | 0 => by
      simp [hg_zero]
  | n + 1 => by
      -- Split off one copy of `r` and apply the induction hypothesis to the remaining multiple.
      have hstep :
          g (((n + 1 : ℕ) : ℝ) • r) ≤ g ((n : ℝ) • r) + g r := by
        simpa [Nat.succ_eq_add_one, add_smul] using hg_subadditive ((n : ℝ) • r) r
      have hih := le_natCast_smul g hg_zero hg_subadditive r n
      calc
        g (((n + 1 : ℕ) : ℝ) • r) ≤ g ((n : ℝ) • r) + g r := hstep
        _ ≤ (n : ℝ) * g r + g r := add_le_add hih le_rfl
        _ = ((n + 1 : ℕ) : ℝ) * g r := by
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-- For a subadditive function `g` with `g 0 = 0`, its value on a nonnegative integer
multiple of a vector is at most that multiple of its value on the vector. -/
theorem le_intCast_smul
    (g : (Fin m → ℝ) → ℝ)
    (hg_zero : g 0 = 0)
    (hg_subadditive : g.Subadditive)
    (r : Fin m → ℝ)
    {z : ℤ}
    (hz_nonneg : 0 ≤ z) :
    g ((z : ℝ) • r) ≤ (z : ℝ) * g r := by
  have hz_nat : ((Int.toNat z : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz_nonneg
  have hz_real : ((Int.toNat z : ℕ) : ℝ) = (z : ℝ) := by
    exact_mod_cast hz_nat
  -- Reduce the nonnegative integer coefficient to the natural-number case.
  simpa [hz_real] using
    le_natCast_smul g hg_zero hg_subadditive r (Int.toNat z)

/-- For a subadditive function `g` with `g 0 = 0`, scaling a vector by a nonnegative
real number that is an integer scales its value by at most the same coefficient
in the sense that `g (t • r) ≤ t * g r`. -/
theorem le_nonneg_integral_smul
    (g : (Fin m → ℝ) → ℝ)
    (hg_zero : g 0 = 0)
    (hg_subadditive : g.Subadditive)
    {r : Fin m → ℝ}
    {t : ℝ}
    (ht_nonneg : 0 ≤ t)
    (ht_int : ∃ z : ℤ, t = (z : ℝ)) :
    g (t • r) ≤ t * g r := by
  rcases ht_int with ⟨z, rfl⟩
  -- Take nonnegativity back along the integer cast.
  have hz_nonneg : 0 ≤ z := by
    exact_mod_cast ht_nonneg
  simpa using
    le_intCast_smul g hg_zero hg_subadditive r hz_nonneg

end Function.Subadditive
