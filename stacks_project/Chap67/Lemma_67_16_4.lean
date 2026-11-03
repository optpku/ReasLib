/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeTheoreticImage.Reduced
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

/- Lemma 67.16.4 (1): Let `S` be a scheme. Let `f : X ⟶ Y` be a morphism of
algebraic spaces over `S`. Assume `X` is reduced. Then the scheme-theoretic
image `Z` of `f` is the reduced induced algebraic space structure on the
closure of `|f|(|X|)`. -/

/- Lemma 67.16.4 (2): Let `S` be a scheme. Let `f : X ⟶ Y` be a morphism of
algebraic spaces over `S` with scheme-theoretic image `Z`. Assume `X` is
reduced. For any étale morphism `φ : V ⟶ Y`, the scheme-theoretic image of
`X ×_Y V ⟶ V` is `Z ×_Y V`. -/

