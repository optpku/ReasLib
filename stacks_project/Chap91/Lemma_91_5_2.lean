/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Thickening.Flat
import StacksCheckRecall

/-!
# Flatness of modules along a strict morphism of first-order thickenings

For a strict morphism of first-order thickenings, an `𝒪_{X'}`-module whose restriction
to `X` is flat over `S` is flat over `S'` if and only if the canonical map
`f^* 𝒥 ⊗ F ⟶ ℐ F'` is an isomorphism, in which case both factor maps are isomorphisms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace (Modules)

open scoped AlgebraicGeometry

noncomputable section

universe u

open AlgebraicGeometry.RingedSpace.Thickening.Hom

/- Lemma 91.5.2 (1) Let `(f, f')` be a morphism of first-order thickenings of ringed spaces
as in Situation 91.3.1. Let `F'` be an `𝒪_{X'}`-module and set `F = i^* F'`. Assume that
`F` is flat over `S` and that `(f, f')` is a strict morphism of thickenings. Then `F'` is
flat over `S'` if and only if the canonical map `f^* 𝒥 ⊗ F ⟶ ℐ F'` is an isomorphism. -/

/- Lemma 91.5.2 (2) Let `(f, f')` be a strict morphism of first-order thickenings of ringed
spaces as in Situation 91.3.1, and let `F'` be an `𝒪_{X'}`-module. If the canonical map
`f^* 𝒥 ⊗ F ⟶ ℐ F'` is an isomorphism, then the first factor
`f^* 𝒥 ⊗ F ⟶ ℐ ⊗ F` is an isomorphism. -/

/- Lemma 91.5.2 (3) Let `(f, f')` be a strict morphism of first-order thickenings of ringed
spaces as in Situation 91.3.1, and let `F'` be an `𝒪_{X'}`-module. If the canonical map
`f^* 𝒥 ⊗ F ⟶ ℐ F'` is an isomorphism, then the second factor
`ℐ ⊗ F ⟶ ℐ F'` is an isomorphism. -/

