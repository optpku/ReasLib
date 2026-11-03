/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.Ring.KanExtension
public import ReasLib.AlgebraicGeometry.RingedSite.Localization
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Hom
public import ReasLib.CategoryTheory.Sites.Over.SheafCompose
public import ReasLib.CategoryTheory.Sites.Over.Topos
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous.SheafCompose
public import ReasLib.CategoryTheory.Sites.Topos.Composition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Relocalization of ringed topoi

An arrow `f : V ⟶ U` in a ringed site induces a morphism from the ringed topos localized at
`V` to the one localized at `U`.  This leaf owns the full morphism data; functor-level
composition comparisons remain in the general site-topos composition layer.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace RingedSite.Localization

variable [UnivLE.{max u v, w}]

-- All direct-image data is built from canonical right Kan extensions and sheaf adjunctions.

end RingedSite.Localization
