/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Flat.Generators
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Localization.Compact
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.CategoryTheory.DerivedCategory.Compact.Generators
public import ReasLib.CategoryTheory.Sites.EnoughObjects
import Mathlib.Tactic.CrossRefAttribute

/-!
# Quasi-compact generators for derived module categories

The localized structure modules represented by quasi-compact objects form the canonical
generating family used to describe compact objects of a ringed-site derived category.
-/

@[expose] public section

open CategoryTheory
-- Local instance justification (defeq pin): the generic ringed-site ModuleCat derived owner is
-- required by the derived-category APIs in this presentation.

open CategoryTheory.ObjectProperty

noncomputable section

universe g w v u

namespace RingedSite.ModuleCat

variable  [UnivLE.{max u v, w}]

namespace QuasiCompactGenerators

end QuasiCompactGenerators

end RingedSite.ModuleCat
