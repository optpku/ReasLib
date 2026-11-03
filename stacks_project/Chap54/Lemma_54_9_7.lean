/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Dualizing
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry.RingedSpace.ModuleDerived.Koszul
open AlgebraicGeometry.Scheme.DerivedQCoh.ProperDualizingComplex
open AlgebraicGeometry.Scheme.Hom.NormalizedDualizingComplex
open RingedSpace.Module.Derived

universe u

/- Lemma 54.9.7 (1): in Situation 54.9.1, the canonical curve dualizing module
of the exceptional divisor is isomorphic to `ωX|_E ⊗ 𝒪_E(-1)`. -/

/- Lemma 54.9.7 (2): for every `n ≥ 0`, the first cohomology of `ωX(n)` vanishes. -/

/- Lemma 54.9.7 (3): the canonical pullback map of Lemma 54.9.6 is locally surjective. -/

