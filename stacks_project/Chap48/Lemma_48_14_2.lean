/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.EffectiveCartierDuality

open AlgebraicGeometry CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry.RingedSpace.ModuleDerived
open AlgebraicGeometry.Scheme.EffectiveCartierDuality

universe u

/- Lemma 48.14.2: for an effective Cartier divisor `i : D ⟶ X`, the canonical map
`Li^*K ⊗ᴸ normalSheaf(i)[-1] ⟶ RHom(𝒪_D, K)` is an isomorphism functorial in
`K ∈ D(𝒪_X)`. -/

