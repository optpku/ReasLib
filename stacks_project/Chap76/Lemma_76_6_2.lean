/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.Algebra.Etale
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Limits

universe u

/- Lemma 76.6.2: Let `S` be a scheme. Let `i : Z ⟶ X` be an immersion of
algebraic spaces over `S`. Let `φ : U ⟶ X` be an étale morphism where `U` is a
scheme. Set `Z_U = U ×_X Z`, which is a locally closed subscheme of `U`. Then
`C_{Z/X,*}|_{Z_U} = C_{Z_U/U,*}` canonically and functorially in `U`. The
identification is the isomorphism `ConormalAlgebra.restrictEtale` of
quasi-coherent `𝒪_{Z_U}`-algebras, with `Z_U` realised as `pullback i φ` and
restriction as `QcAlgebraUnder.pullback` along `Hom.Conormal.toZ`. -/

#check (AlgebraicGeometry.AlgebraicSpace.isImmersion_pullback_snd :
    ∀ {S : Scheme.{u}} {Z X W : AlgebraicSpace S} (i : Z ⟶ X) (φ : W ⟶ X)
      [IsImmersion i] [HasPullback i φ], IsImmersion (pullback.snd i φ))
