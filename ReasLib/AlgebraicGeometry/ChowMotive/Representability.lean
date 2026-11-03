/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowMotive.Duality
public import ReasLib.AlgebraicGeometry.ChowMotive.ChowGroup
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.CategoryTheory.Yoneda

@[expose] public section

open CategoryTheory
open AlgebraicGeometry AlgebraicGeometry.Correspondence

noncomputable section

universe u

namespace ChowMotive

variable {k : Type u} [Field k]

/-- The degree identity identifying a Tate corepresenter with the Chow degree. -/
theorem chowTate_degree (i m : ℤ) : i + m = m - -i := by
  ring

end ChowMotive
