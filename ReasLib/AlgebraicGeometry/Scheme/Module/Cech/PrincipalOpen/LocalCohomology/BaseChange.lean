/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedSubset.Sheafification
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedSubset.Derived.BaseChange.InverseImage
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cech.PrincipalOpen.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cech.PrincipalOpen.LocalCohomology

@[expose] public section

/-!
# Principal-open Čech and local-cohomology base change

This module compares pullback of an extended principal-open Čech complex with pullback of the
corresponding derived object with support, including the upper cohomology and class maps.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ComplexShape TopologicalSpace
open SheafOfModules.ClosedSubset
open AlgebraicGeometry.RingedSpace.ModuleDerived.Cohomology

noncomputable section

universe u

namespace ModuleCech.BaseChange

/-- Ordinary pullback of a scheme module agrees with the underlying ringed-space pullback. -/
noncomputable def coefficientPullback {X X' : Scheme.{u}} (g : X' ⟶ X)
    (ℱ : X.Modules) :
    (RingedSpace.Hom.pullback g.toLRSHom.toShHom).obj
        ((Scheme.Modules.toRingedSpace X).obj ℱ) ⟶
      (Scheme.Modules.toRingedSpace X').obj ((Scheme.Modules.pullback g).obj ℱ) :=
  𝟙 _

/-- The canonical comparison from pullback of a finite direct sum to the corresponding direct
sum of pulled-back scheme modules. -/
noncomputable def sectionSumPullback {X X' : Scheme.{u}} (g : X' ⟶ X) {c : ℕ}
    (ℱ : X.Modules) :
    (RingedSpace.Hom.pullback g.toLRSHom.toShHom).obj
        ((Scheme.Modules.toRingedSpace X).obj (⨁ (fun _ : Fin c ↦ ℱ))) ⟶
      (Scheme.Modules.toRingedSpace X').obj
        (⨁ (fun _ : Fin c ↦ (Scheme.Modules.pullback g).obj ℱ)) :=
  (Scheme.Modules.toRingedSpace X').map
    (Functor.biproductComparison (Scheme.Modules.pullback g) (fun _ : Fin c ↦ ℱ))

end ModuleCech.BaseChange
