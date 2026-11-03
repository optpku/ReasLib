/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Category.Cat
public import ReasLib.AlgebraicGeometry.Scheme.Cone.Category
public import ReasLib.AlgebraicGeometry.Scheme.VectorBundle.Graded

/-!
# Explicit category data for graded vector bundles

Identity and composition are inherited from the underlying cone morphisms and are packaged as
an explicit category value without registering a category instance on vector bundles.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable (S : Scheme.{u})

namespace VectorBundleHom

end VectorBundleHom

end AlgebraicGeometry.Scheme
