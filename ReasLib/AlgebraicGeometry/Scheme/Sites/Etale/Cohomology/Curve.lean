/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve
public import ReasLib.AlgebraicGeometry.Scheme.Variety.FundamentalExactSequence
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Units
public import ReasLib.CategoryTheory.Sites.HigherDirectImage

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Etale.Small
  CategoryTheory CategoryTheory.Limits

universe u

noncomputable section

namespace AlgebraicGeometry.SchemeOverField

end AlgebraicGeometry.SchemeOverField
