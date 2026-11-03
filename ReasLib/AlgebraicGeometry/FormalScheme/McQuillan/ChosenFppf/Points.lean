/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.CategoryTheory.Yoneda
public import ReasLib.AlgebraicGeometry.FormalScheme.McQuillan
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.ChosenPresentation

/-!
# Formal-scheme points on a chosen big fppf site

The lifted Hom presheaves of formal schemes form a sheaf-valued functor.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite
open AlgebraicGeometry AlgebraicGeometry.ChosenBigFppfSite

namespace AlgebraicGeometry.McQuillan.FormalScheme

end AlgebraicGeometry.McQuillan.FormalScheme
