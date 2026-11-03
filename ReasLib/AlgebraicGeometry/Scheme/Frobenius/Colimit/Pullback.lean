/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Core
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Composition
public import ReasLib.AlgebraicGeometry.Scheme.Frobenius.Colimit.VectorBundle
public import ReasLib.CategoryTheory.Functor.AsSmall
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Composition
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Identity

/-!
# Pullback on Frobenius-colimit module models

This module constructs pullback both on vector bundles and on finite locally free modules over
Frobenius-colimit structure sheaves.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.FrobeniusColimit

namespace ModuleModel

end ModuleModel

end AlgebraicGeometry.Scheme.FrobeniusColimit
