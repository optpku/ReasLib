/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.Map.Composition

/-!
# Lemma 71.12.2

Functoriality of relative Proj of algebraic spaces is transitive: the domain of
the composite is the inverse image `r_ψ ⁻¹(U(φ))`, the morphism is the restricted
composite `r_φ ∘ r_ψ`, and the twist comparison is `θ_ψ ∘ r_ψ^* θ_φ`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open SheafOfModules.RingedSite

universe u
variable {S : Scheme.{u}} {X P Q R : AlgebraicSpace S}

variable {πP : P ⟶ X} {πQ : Q ⟶ X} {πR : R ⟶ X}

/- Lemma 71.12.2
The canonical map for a composite graded algebra map is the restricted composite,
including its open domain and the comparison in every integral Serre degree.
-/

/- Lemma 71.12.2 (1)
The domain of the composite relative-Proj map is the inverse-image open
`r_ψ ⁻¹(U(φ))` in `R`.
-/

/- Lemma 71.12.2 (2)
The composite morphism is `r_φ ∘ r_ψ` restricted to `U(ψ ∘ φ)`.
-/

/- Lemma 71.12.2 (3)
The degreewise twist comparison of the composite is `θ_ψ ∘ r_ψ^* θ_φ`.
-/

