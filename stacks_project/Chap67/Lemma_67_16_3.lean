/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeTheoreticImage.QuasiCompact
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

/- Lemma 67.16.3 (1): Let `S` be a scheme. Let `f : X ⟶ Y` be a quasi-compact
morphism of algebraic spaces over `S`. Then the sheaf of ideals
`I = Hom.idealSheafSubobject f = Ker(𝒪_Y ⟶ f_* 𝒪_X)` is quasi-coherent. -/

/- Lemma 67.16.3 (2): Let `S` be a scheme. Let `f : X ⟶ Y` be a quasi-compact
morphism of algebraic spaces over `S` with scheme-theoretic image `Z`. Then `Z`
is the closed subspace corresponding to `I = Hom.idealSheafSubobject f`. -/

/- Lemma 67.16.3 (3): Let `S` be a scheme. Let `f : X ⟶ Y` be a quasi-compact
morphism of algebraic spaces over `S` with scheme-theoretic image `Z`. For any
étale morphism `φ : V ⟶ Y`, the scheme-theoretic image of `X ×_Y V ⟶ V` is
`Z ×_Y V`, as the closed inverse image of `ι` along `φ`. -/

/- Lemma 67.16.3 (4): Let `S` be a scheme. Let `f : X ⟶ Y` be a quasi-compact
morphism of algebraic spaces over `S` with scheme-theoretic image `Z`. Then
`|f|(|X|) ⊂ |Z|` is dense in `|Z|`. -/

