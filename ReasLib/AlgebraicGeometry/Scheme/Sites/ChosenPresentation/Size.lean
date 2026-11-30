/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.Basic.Countable.Defs
public import ReasLib.AlgebraicGeometry.Scheme.Sites.ChosenPresentation
public import ReasLib.AlgebraicGeometry.Scheme.Size
public import ReasLib.SetTheory.Cardinal.Bound

/-!
# Size closure of chosen big scheme sites

Size closure ensures that bounded-size schemes and countable coproducts of
represented schemes are represented in the chosen carrier.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.ChosenBigSite

variable {P : Precoverage Scheme.{u}}

namespace IsSizeClosed

end IsSizeClosed

end AlgebraicGeometry.ChosenBigSite

namespace AlgebraicGeometry.SchAlphaBigSite

end AlgebraicGeometry.SchAlphaBigSite
