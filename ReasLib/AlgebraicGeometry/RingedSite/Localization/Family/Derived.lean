/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Composition
public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Family
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.LocallyGiven

/-!
# Derived slice components of a semi-representable family

The product decomposition `Mod(O_K) ≌ ∏ᵢ Mod(O_{U_i})` is inherited
by derived categories: restriction to the `i`-th slice is the exact derived functor of
`AtSR.component`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open RingedSite
open RingedSite.Hom
open RingedSite.ModuleDerived
open scoped SemiRepresentableFamily

noncomputable section

universe ι u v w

namespace RingedSite.Localization.AtSR

variable [UnivLE.{max u v, w}] [UnivLE.{max ι u v, w}]

end RingedSite.Localization.AtSR
