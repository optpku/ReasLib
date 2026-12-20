/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Tactic.NormNum

/-!
# Diagonal evaluations of Fréchet derivatives

Evaluating an iterated Fréchet derivative on the same vector in every
argument gives its diagonal evaluation in that direction. Multilinearity
makes the second diagonal derivative even and the third diagonal derivative
odd under reversal of the direction.
-/

@[expose] public section

noncomputable section

namespace ReasLib

open scoped BigOperators

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The second Fréchet derivative of `f` at `x`, evaluated twice in the direction `u`. -/
abbrev secondDirectionalFDeriv (f : E → F) (x u : E) : F :=
  iteratedFDeriv ℝ 2 f x (fun _ ↦ u)

/-- The second diagonal Fréchet derivative is even in its direction. -/
theorem secondDirectionalFDeriv_neg (f : E → F) (x u : E) :
    secondDirectionalFDeriv f x (-u) = secondDirectionalFDeriv f x u := by
  calc
    secondDirectionalFDeriv f x (-u) =
        (iteratedFDeriv ℝ 2 f x) (fun _ : Fin 2 ↦ (-1 : ℝ) • u) := by
          simp only [secondDirectionalFDeriv, neg_one_smul]
    _ = (∏ _ : Fin 2, (-1 : ℝ)) • secondDirectionalFDeriv f x u :=
      (iteratedFDeriv ℝ 2 f x).map_smul_univ (fun _ ↦ (-1 : ℝ)) (fun _ ↦ u)
    _ = secondDirectionalFDeriv f x u := by norm_num

/-- The third Fréchet derivative of `f` at `x`, evaluated three times in the direction `u`. -/
abbrev thirdDirectionalFDeriv (f : E → F) (x u : E) : F :=
  iteratedFDeriv ℝ 3 f x (fun _ ↦ u)

/-- The third diagonal Fréchet derivative is odd in its direction. -/
theorem thirdDirectionalFDeriv_neg (f : E → F) (x u : E) :
    thirdDirectionalFDeriv f x (-u) = -thirdDirectionalFDeriv f x u := by
  calc
    thirdDirectionalFDeriv f x (-u) =
        (iteratedFDeriv ℝ 3 f x) (fun _ : Fin 3 ↦ (-1 : ℝ) • u) := by
          simp only [thirdDirectionalFDeriv, neg_one_smul]
    _ = (∏ _ : Fin 3, (-1 : ℝ)) • thirdDirectionalFDeriv f x u :=
      (iteratedFDeriv ℝ 3 f x).map_smul_univ (fun _ ↦ (-1 : ℝ)) (fun _ ↦ u)
    _ = -thirdDirectionalFDeriv f x u := by norm_num

end ReasLib
