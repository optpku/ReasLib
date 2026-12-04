/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Coextension
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Adjunction
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Equivalence
public import ReasLib.CategoryTheory.Adjunction.RightIso

/-!
# Derived restriction of scalars and equivalences

This module re-exports the change-of-scalars adjunctions in which derived restriction
of scalars is right adjoint to derived extension and left adjoint to derived coextension.
It also exposes the passage from equivalences of abelian categories to equivalences of
their unbounded derived categories and the comparison of right adjoints induced by a
natural isomorphism of their left adjoints.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.ModuleCat

end CategoryTheory.ModuleCat
