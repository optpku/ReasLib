/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Farkas

/-!
# Rational nonnegative solutions

A finite row-vector system with rational coefficients and right-hand side
has a nonnegative rational solution whenever it has a nonnegative real
solution. The proof casts rational row multipliers into the reals and
transfers the Farkas feasibility criterion back to the rationals. The module
also provides the specialization to a two-column matrix.
-/

public section

open scoped BigOperators Matrix

namespace Matrix

/-- A finite rational row-vector system that has a nonnegative real solution also has a
nonnegative rational solution. -/
lemma exists_rat_nonneg_vecMul
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℚ)
    (d : κ → ℚ)
    (hreal :
      ∃ xR : ι → ℝ,
        (xR ᵥ* (M.map (Rat.castHom ℝ)) = fun j ↦ (d j : ℝ)) ∧ 0 ≤ xR) :
    ∃ xQ : ι → ℚ, xQ ᵥ* M = d ∧ 0 ≤ xQ := by
  rcases hreal with ⟨xR, hxR_row, hxR_nonneg⟩
  have hreal_transpose :
      ∃ xR : ι → ℝ,
        (M.transpose.map (Rat.castHom ℝ)) *ᵥ xR = (fun j ↦ (d j : ℝ)) ∧ 0 ≤ xR := by
    refine ⟨xR, ?_, hxR_nonneg⟩
    -- Transpose the row-vector system to apply the column-system multiplier criterion.
    simpa [Matrix.transpose_map] using
      (Matrix.mulVec_transpose (M.map (Rat.castHom ℝ)) xR).trans hxR_row
  have hreal_multipliers :
      ∀ u : κ → ℝ,
        u ᵥ* (M.transpose.map (Rat.castHom ℝ)) ≤ 0 →
          u ⬝ᵥ (fun j ↦ (d j : ℝ)) ≤ 0 :=
    (feasible_nonnegative_linear_system_iff_nonpositive_row_multipliers
      (M.transpose.map (Rat.castHom ℝ))
      (fun j ↦ (d j : ℝ))).mp hreal_transpose
  have hrat_multipliers :
      ∀ u : κ → ℚ, u ᵥ* M.transpose ≤ 0 → u ⬝ᵥ d ≤ 0 := by
    intro u hu
    let uR : κ → ℝ := fun j ↦ (u j : ℝ)
    have huR :
        uR ᵥ* (M.transpose.map (Rat.castHom ℝ)) ≤ 0 := by
      intro i
      -- Cast the rational multiplier inequality componentwise to `ℝ`.
      have hi : (u ᵥ* M.transpose) i ≤ 0 := hu i
      have hiR : ((u ᵥ* M.transpose) i : ℝ) ≤ 0 := by
        exact_mod_cast hi
      simpa [uR, Matrix.vecMul, dotProduct] using hiR
    have huR_dot : uR ⬝ᵥ (fun j ↦ (d j : ℝ)) ≤ 0 := hreal_multipliers uR huR
    have hu_dot_cast : (((u ⬝ᵥ d : ℚ) : ℝ)) ≤ 0 := by
      simpa [uR, dotProduct] using huR_dot
    exact_mod_cast hu_dot_cast
  obtain ⟨xQ, hxQ, hxQ_nonneg⟩ :=
    (feasible_nonnegative_linear_system_iff_nonpositive_row_multipliers M.transpose d).mpr
      hrat_multipliers
  refine ⟨xQ, ?_, hxQ_nonneg⟩
  -- Return from the transpose-column system to the original row-vector equation.
  simpa [Matrix.mulVec_transpose] using hxQ

/-- A feasible nonnegative real row system with two rational columns has a nonnegative
rational solution. -/
lemma exists_rat_nonneg_vecMul_finTwo
    {ι : Type*} [Fintype ι]
    (M : Matrix ι (Fin 2) ℚ)
    (d : Fin 2 → ℚ)
    (hreal :
      ∃ xR : ι → ℝ,
        (xR ᵥ* (M.map (Rat.castHom ℝ)) = fun j ↦ (d j : ℝ)) ∧ 0 ≤ xR) :
    ∃ xQ : ι → ℚ, xQ ᵥ* M = d ∧ 0 ≤ xQ :=
  exists_rat_nonneg_vecMul M d hreal

end Matrix
