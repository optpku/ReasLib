/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.SmoothStratification

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

/- Lemma 37.55.1: near a generic point of an irreducible component of a reduced base, a
finite-presentation morphism admits, after a surjective universally injective finite locally free
base change, a finite filtration by finite-type closed subschemes whose initial stage is a
thickening and whose locally closed strata are smooth over the new base. -/

