/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.InternalHom.Finiteness
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.CohomologyIn
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.ClosedSubset.Perfect.Compact
public import ReasLib.CategoryTheory.Pretriangulated.CompactObject.Resolution
public import ReasLib.CategoryTheory.Pretriangulated.CompactObject.Factorization
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyColimit.Homological.SelectedCoproduct

/-!
# Tools for tensor annihilation and perfect complexes with closed support

This module reexports finiteness tools for derived internal Hom and the
perfectness and compactness interface for quasicoherent complexes with closed
support. Its triangulated-category imports provide resolutions and factorization
tools for compact objects, and homological functors on homotopy colimits built
from selected coproducts.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.DerivedCategory
open CategoryTheory.MonoidalCategory
open DerivedCategory.TStructure

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh.SupportedOn

variable {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]

end AlgebraicGeometry.Scheme.DerivedQCoh.SupportedOn
