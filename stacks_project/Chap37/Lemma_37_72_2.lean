/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.Vanishing
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Lemma 37.72.2: if `f : X ⟶ Y` is proper, the fibre over `y` has dimension at most one,
and `H¹(X_y, 𝒪_{X_y})` vanishes, then on some open neighbourhood `V` of `y` the restriction
of `R¹ f_* 𝒪_X` vanishes, as does `R¹ f'_* 𝒪_{X'}` after every cartesian base change of
`f ∣_ V`. -/

