/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OpenSubspace.EtaleImage
import StacksCheckRecall

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

/- Lemma 66.4.10 (1): let `S` be a scheme. Let `X` be an algebraic space over `S`. Let
`U` be a scheme and let `f : U ⟶ X` be an étale morphism. Let `X' ⊂ X` be the open
subspace corresponding to the open `|f|(|U|) ⊂ |X|` via Lemma 66.4.8. Then `f` factors
through a surjective étale morphism `f' : U ⟶ X'`. -/

/- Lemma 66.4.10 (2): moreover, if `R = U ×_X U`, then `R = U ×_{X'} U`. -/

/- Lemma 66.4.10 (3): moreover, if `R = U ×_X U`, then `X'` has the presentation
`X' = U/R`. -/

