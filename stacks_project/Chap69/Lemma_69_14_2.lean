/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Coherent.Devissage
import StacksCheckRecall

/-!
# Lemma 69.14.2

On a Noetherian algebraic space, a coherent module whose scheme-theoretic support
is reduced with irreducible underlying space admits a dévissage step: a monomorphism
from the pushforward of a finite coproduct of a nonzero coherent ideal sheaf, with
cokernel supported on a proper closed subset of the support.
-/

@[expose]
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules

noncomputable section

universe u

/- Lemma 69.14.2: let `S` be a scheme, let `X` be a Noetherian algebraic space over
`S`, and let `F` be a coherent `𝒪_X`-module. If `i : Z ⟶ X` is a scheme-theoretic
support of `F` with `Z` reduced and `|Z|` irreducible, then there exist an integer
`r > 0`, a nonzero ideal sheaf `I ⊂ 𝒪_Z`, and a monomorphism
`(pushforward i).obj (∐ fun _ : Fin r ↦ I.toModule) ⟶ F` of coherent sheaves whose
cokernel is supported on a proper closed subspace of `Z`. -/

