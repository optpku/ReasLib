/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.DeligneSystem.Comparison
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory DerivedCategory.Bounded.CohomologyIn
open AlgebraicGeometry.Scheme.ModuleDerived
open scoped DerivedCategory.CohomologyIn

noncomputable section

universe v

variable {X U : Scheme.{v}} {j : U ⟶ X}
variable [IsNoetherian X] [IsNoetherian U] [IsOpenImmersion j]

variable (L : Dᵇ[SheafOfModules.isCoherent X.ringCatSheaf])

/- Lemma 48.30.1: for an open immersion of Noetherian schemes, restriction induces a bijection
from the colimit of morphisms out of the stages of a Deligne system to morphisms out of its
constant restricted value, for every bounded coherent target. -/

