/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.AlgebraicGeometry.Scheme.Reduction.Over

/-!
# Reduced schemes over a base as a coreflective subcategory
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Over

/-- The full subcategory of schemes over `S` whose underlying scheme is reduced. -/
@[stacks 0356 "relative reduced-scheme full subcategory"]
abbrev Reduced (S : Scheme.{u}) : Type (u + 1) :=
  ObjectProperty.FullSubcategory
    (fun X : CategoryTheory.Over S ↦ IsReduced X.left)

namespace Reduced

/-- The inclusion of reduced schemes over `S`. -/
@[stacks 0356 "relative reduced-scheme inclusion"]
abbrev ι (S : Scheme.{u}) : Reduced S ⥤ CategoryTheory.Over S :=
  ObjectProperty.ι (fun X : CategoryTheory.Over S ↦ IsReduced X.left)

end Reduced

end AlgebraicGeometry.Over
