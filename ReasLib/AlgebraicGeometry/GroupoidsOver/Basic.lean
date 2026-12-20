/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Scheme
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Slice
public import ReasLib.CategoryTheory.Fibered.InSets.Bicategory
public import ReasLib.CategoryTheory.Fibered.BasedCategory.InGroupoids.PseudoPullback

/-!
# Categories fibred in groupoids over schemes

The standard universe-pinned groupoid fibration bicategory over `Over S`, together
with its canonical slice fibrations. Representability properties live in their
own source-facing layer and are not required for these basic data.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-- Categories fibred in groupoids over the big fppf site `(Sch/S)_fppf`. -/
abbrev GroupoidsOver (S : Scheme.{u}) :=
  FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u} (Over S)

namespace GroupoidsOver

end GroupoidsOver

end AlgebraicGeometry
