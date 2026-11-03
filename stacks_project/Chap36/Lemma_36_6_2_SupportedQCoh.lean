/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap36.«36_3_5_1_DerivedQCoh»
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.ClosedSubset

@[expose] public section

open CategoryTheory
open CategoryTheory.ObjectProperty

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

#check
  (quasiCoherentOnSupport :
    ∀ (X : Scheme.{u}) (T : TopologicalSpace.Closeds X),
      ObjectProperty
        (SheafOfModules.ClosedSubset.SupportedDerived X.toRingedSpace.ringCatSheaf T))

#check
  (SupportedOn :
    ∀ (X : Scheme.{u}) (T : TopologicalSpace.Closeds X), Type (u + 1))

namespace SupportedOn

end SupportedOn

end AlgebraicGeometry.Scheme.DerivedQCoh
