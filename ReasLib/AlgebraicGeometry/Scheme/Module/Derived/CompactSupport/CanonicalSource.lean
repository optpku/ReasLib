/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CompactSupport.SourceRestriction
public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CompactSupport.CompactificationChange

/-!
# Compactification tools for compact-support cohomology

This module gathers source-restriction and compactification-change tools for
separated schemes of finite type over a field. It exports the compactification
and derived functor interfaces used for upper shriek, as well as the common
dense refinements used to compare two compactifications of the same scheme.
-/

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
