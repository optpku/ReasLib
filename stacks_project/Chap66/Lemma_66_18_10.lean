/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.FMapHom
import StacksCheckRecall

/-!
# Lemma 66.18.10

Canonical bijections between morphisms into small étale pushforward, morphisms out of small
étale inverse image, and `f`-maps of sheaves of sets.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 66.18.10: Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S`.
For sheaves of sets `𝒢` on `Y_étale` and `ℱ` on `X_étale`, maps `𝒢 ⟶ f_small,* ℱ`,
maps `f_small⁻¹ 𝒢 ⟶ ℱ`, and `f`-maps from `𝒢` to `ℱ` are canonically bijective. -/

