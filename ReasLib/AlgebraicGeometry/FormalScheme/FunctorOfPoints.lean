/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.CategoryTheory.Yoneda
public import ReasLib.AlgebraicGeometry.FormalScheme.Scheme
public import ReasLib.AlgebraicGeometry.FormalScheme.Size
public import ReasLib.AlgebraicGeometry.Scheme.SmallBoundClosed

/-!
# Functor of points of a formal scheme

The functor of points of a formal scheme, restricted to a full subcategory of
schemes, is the Yoneda embedding whiskered along the comparison functor
`Scheme.toFormalScheme`.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.FormalScheme

end AlgebraicGeometry.FormalScheme
