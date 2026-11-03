/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Grothendieck
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Coherator
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pushforward
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived

/-!
# Derived Functors for Quasicoherent Modules

This module defines the unbounded right-derived coherator and quasicoherent pushforward using
K-injective resolutions, together with their canonical comparison units and universal-property
instances.
-/

@[expose] public section

open CategoryTheory
open ComplexShape
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.QCoh.Derived

end AlgebraicGeometry.Scheme.QCoh.Derived
