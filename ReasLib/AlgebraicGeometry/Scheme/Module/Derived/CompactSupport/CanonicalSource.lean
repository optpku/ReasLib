/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CompactSupport.SourceRestriction
public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CompactSupport.CompactificationChange

@[expose] public section
open AlgebraicGeometry CategoryTheory
open RingedSpace.ModuleDerived.KFlat
open scoped DerivedCategory.CohomologyIn
noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport
variable {k : Type u} [Field k]

variable (U U' : Scheme.FiniteTypeSeparatedOver (Spec (CommRingCat.of k)))

end AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport
