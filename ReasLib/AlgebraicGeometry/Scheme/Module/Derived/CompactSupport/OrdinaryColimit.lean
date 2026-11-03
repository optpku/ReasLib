/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CompactSupport.IdealPowerDuality
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Cohomology.ProperSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.RightAdjoint.PlusModel
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Monoidal

/-!
# The geometric ordinary-colimit comparison on an ideal complement

The constant restriction of I^n O_X is obtained by inverting its specified
inclusion after pullback. Stage classes are restricted through that map and
the derived pullback unit comparison, preserving the ground-field action.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open RingedSpace.ModuleDerived.KFlat Scheme.Hom DerivedCategory.TStructure
open Scheme.DerivedQCoh.ProperDualizingComplex Scheme.ModuleDerived.Cohomology
open Scheme.Modules.IdealPowerComplex

noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport.IdealDuality

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsNoetherian X]

variable (q : X ⟶ Spec (CommRingCat.of k)) [IsProper q]
variable (M : Scheme.DerivedQCoh X)
variable (hM : DerivedCategory.cohomologyIn (SheafOfModules.isCoherent X.ringCatSheaf) M.obj)
variable (hMb : (t.plus : ObjectProperty (RingedSpace.ModuleDerived X.toRingedSpace)) M.obj)

end AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport.IdealDuality
