/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingComplex
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Shift
public import ReasLib.CategoryTheory.DerivedCategory.Ext
public import ReasLib.CategoryTheory.DerivedCategory.Ext.TStructure
public import ReasLib.CategoryTheory.Shift.ShiftedHom.Equiv
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.NewUpperShriek.Assignment
public import ReasLib.AlgebraicGeometry.Scheme.FiniteTypeSeparatedOver.Base
public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek.Composition
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Functoriality
public import ReasLib.CategoryTheory.Monoidal.Closed.Triangulated
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.DeligneSystem.ExtensionByZero
public import ReasLib.Algebra.Category.ModuleCat.FiniteDual

/-!
# Common ideal-power diagrams for compact-support duality

The ideal stages and inclusions are the existing localized ideal-power complexes.
Ordinary stages use RHom precomposition; compact stages use tensoring by the
same ideal stages. Their pairings are the specified normalized proper pairings.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open Scheme.Hom DerivedCategory.TStructure
open Scheme.DerivedQCoh.ProperDualizingComplex
open Scheme.Modules.IdealPowerComplex

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport.IdealDuality

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsNoetherian X]

/-- The fixed cochain representative O_X[0] used by the existing ideal-power
construction, before forming either of the duality diagrams. -/
abbrev unitComplex : CochainComplex X.Modules ℤ :=
  (CochainComplex.singleFunctor X.Modules 0).obj (SheafOfModules.unit X.ringCatSheaf)

variable (q : X ⟶ Spec (CommRingCat.of k)) [IsProper q]
variable (M : Scheme.DerivedQCoh X)
variable (hM : DerivedCategory.cohomologyIn (SheafOfModules.isCoherent X.ringCatSheaf) M.obj)
variable (hMb : (t.plus : ObjectProperty (RingedSpace.ModuleDerived X.toRingedSpace)) M.obj)

end AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport.IdealDuality
