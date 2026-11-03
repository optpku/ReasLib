/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Deformation.Perturbation
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Hom.Deformation

noncomputable section

universe u

/- Lemma 76.17.2: Let `S` be a scheme. Let `B` be an algebraic space over `S`.
Let `(a, a') : (X ⊂ X') ⟶ (Y ⊂ Y')` be a morphism of first-order thickenings
over `B`. Let `θ : a^* Ω_{Y/B} ⟶ C_{X/X'}` be an `𝒪_X`-linear map. Then there
exists a unique morphism of pairs `(b, b')` such that (1) and (2) of
Lemma 76.17.1 hold and the derivation `D` of Lemma 76.17.1 satisfies
`(a')^♯ - (b')^♯ = D = d_{Y/B} ∘ θ`. -/

