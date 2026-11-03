/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.EtalePullback
import StacksCheckRecall

/-!
# Lemma 66.26.1

For an étale morphism `f : X ⟶ Y` of algebraic spaces over a scheme `S`, one has
`f_small⁻¹ 𝒪_Y = 𝒪_X` and `f^* 𝒢 = f_small⁻¹ 𝒢` for sheaves of `𝒪_Y`-modules, and in
particular `f^* : Mod(𝒪_Y) ⥤ Mod(𝒪_X)` is exact.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Sheaf.InternalModule

universe u

/- Lemma 66.26.1 (1): `f_small⁻¹ 𝒪_Y = 𝒪_X` as an isomorphism of the inverse-image structure
map of `ringedToposHom f`. -/

/- Lemma 66.26.1 (2): `f^* 𝒢 = f_small⁻¹ 𝒢` on underlying sheaves, for any sheaf of
`𝒪_Y`-modules `𝒢`. -/

/- Lemma 66.26.1 (3): in particular, `f^* : Mod(𝒪_Y) ⥤ Mod(𝒪_X)` is exact. -/

