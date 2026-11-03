/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.InternalHom.FinitePresentation
import StacksCheckRecall

/-!
# Lemma 103.10.8

On an algebraic stack, sheaf Hom from a finitely presented `𝒪_X`-module into a
quasi-coherent module agrees in `Mod(X_étale, 𝒪_X)` and `Mod(𝒪_X)`, lies in
`LQCoh^{fbc}(𝒪_X)`, and its image under `Q` represents `Hom(H ⊗ F, G)`.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver CategoryTheory

universe u

variable {S : Scheme.{u}} {X : GroupoidsOver S} 

/- Lemma 103.10.8 (1): the internal Homs computed in the fppf and étale module categories agree. -/

/- Lemma 103.10.8 (2): the common value is locally quasi-coherent with flat base change. -/

/- Lemma 103.10.8 (3): the quasi-coherent internal Hom is Q of the common sheaf Hom. -/

/- Lemma 103.10.8 (4): the quasi-coherent internal Hom represents Hom_X(H ⊗ F, G). -/

