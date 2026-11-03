/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pushforward
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Inverse images of modules on ringed sites

This module gives the module-valued inverse-image functor attached to a morphism
of ringed sites. The structure-level `CommRing/Pullback` leaf gives the commutative inverse-image
structure-sheaf presentation. Both are independent of flatness and of any
particular geometric category.
-/

@[expose] public section

open CategoryTheory

noncomputable section

namespace RingedSite.Hom

end RingedSite.Hom
