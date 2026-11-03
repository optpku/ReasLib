/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.InternalHom
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CompactSupport.SourceExtension
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CompactSupport.OpenDualizing
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CompactSupport.ChosenRealization
public import ReasLib.CategoryTheory.Monoidal.Closed.Functoriality

@[expose] public section
open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalClosed
open RingedSpace.ModuleDerived.KFlat
open DerivedCategory.Bounded.CohomologyIn
open scoped DerivedCategory.CohomologyIn
noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport
variable {k : Type u} [Field k] {X U : Scheme.{u}}
variable [IsNoetherian X] [IsNoetherian U]

variable (q : X ⟶ Spec (CommRingCat.of k)) [IsProper q]
variable (j : U ⟶ X) [IsOpenImmersion j]

end AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport
