/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.DeligneSystem.ProExtension
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.ModuleDerived
open DerivedCategory.Bounded.CohomologyIn
open scoped DerivedCategory.CohomologyIn

noncomputable section

universe v

/- Lemma 48.30.3 (1): every morphism between the constant restricted values of two Deligne
systems extends uniquely to a morphism between their pro-objects. -/

/- Lemma 48.30.3 (2): every bounded complex with coherent cohomology on `U` is the constant
restricted value of a Deligne system on `X`. -/

/- Lemma 48.30.3 (3): two Deligne systems extending the same bounded coherent object determine
uniquely isomorphic pro-objects, with the isomorphism restricting to the chosen identification of
their values. -/

