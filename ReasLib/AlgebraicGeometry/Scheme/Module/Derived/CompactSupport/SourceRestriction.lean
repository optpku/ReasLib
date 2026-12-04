/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CompactSupport.SourceNormalization

/-!
# Source normalization for compact support

This module re-exports the source normalization for compactly supported
cohomology. The setting for source restriction is a pair of nested open
immersions, with the larger open in a proper scheme over a field.
-/

@[expose] public section
open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalClosed
open RingedSpace.ModuleDerived.KFlat
open DerivedCategory.Bounded.CohomologyIn
open scoped DerivedCategory.CohomologyIn
noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport
variable {k : Type u} [Field k] {X U U' : Scheme.{u}}
variable [IsNoetherian X] [IsNoetherian U] [IsNoetherian U']

variable (q : X ⟶ Spec (CommRingCat.of k)) [IsProper q]
variable (j : U ⟶ X) (i : U' ⟶ U) [IsOpenImmersion j] [IsOpenImmersion i]

end AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport
