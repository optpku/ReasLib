/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OverField.GlobalSections
public import ReasLib.AlgebraicGeometry.WeilCohomology.PreWeil.AxiomA8

@[expose] public section

noncomputable section

open CategoryTheory
open AlgebraicGeometry

universe u v w

#check (AlgebraicGeometry.SchemeOverField.globalSectionsSpec :
  ∀ {k : Type u} [Field k], SchemeOverField k → SchemeOverField k)

