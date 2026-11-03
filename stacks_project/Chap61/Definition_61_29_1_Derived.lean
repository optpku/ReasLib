/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ProEtale.Derived.Basic

/-! Source-facing bridge for the reusable pro-étale derived-category API. -/

@[expose] public section

open CategoryTheory
open CategoryTheory.Sheaf
open AlgebraicGeometry
open AlgebraicGeometry.Scheme

universe u v

#check @AlgebraicGeometry.Scheme.ProetaleModuleSheaf

#check @AlgebraicGeometry.Scheme.ProetaleDerived

#check @AlgebraicGeometry.Scheme.ProetaleDerived.constantCoefficientRing
#check @AlgebraicGeometry.Scheme.ProetaleDerived.constantCoefficientRing_ringSheafIso

#check @AlgebraicGeometry.Scheme.ProetaleDerived.constantCoefficientToSheafify
#check @AlgebraicGeometry.Scheme.ProetaleDerived.constantCoefficientIdeal

