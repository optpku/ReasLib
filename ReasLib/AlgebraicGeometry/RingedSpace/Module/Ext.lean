/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.IsomorphismClasses
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Grothendieck
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Monoidal
public import ReasLib.CategoryTheory.Monoidal.Closed.Exactness
public import ReasLib.Topology.Sheaves.Abelian.Sheafification

/-!
# Ext of module sheaves on ringed spaces

Sheaf Ext is right-derived internal Hom. Global Ext from the structure module is identified
with cohomology of the underlying additive sheaf.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalClosed AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Ext

end AlgebraicGeometry.RingedSpace.Ext
