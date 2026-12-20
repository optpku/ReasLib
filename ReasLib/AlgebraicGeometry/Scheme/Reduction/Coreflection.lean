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
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Factorization
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Reduced

/-!
# Reduced schemes as a coreflective subcategory

The canonical reducedness instance on a full-subcategory object is global in
this namespace, so the universal property does not reconstruct it locally.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

/-- The full subcategory of reduced schemes. -/
@[stacks 0356 "reduced-scheme full subcategory"]
abbrev Reduced : Type (u + 1) :=
  ObjectProperty.FullSubcategory (IsReduced : ObjectProperty Scheme.{u})

namespace Reduced

/-- The inclusion of reduced schemes into schemes. -/
@[stacks 0356 "reduced-scheme inclusion"]
abbrev ι : Reduced.{u} ⥤ Scheme.{u} :=
  ObjectProperty.ι (IsReduced : ObjectProperty Scheme.{u})

end Reduced

end AlgebraicGeometry.Scheme
