/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.Splitting.AffineLocalization
public import stacks_project.Chap79.Lemma_79_15_9
import StacksCheckRecall

/-!
# Splitting after an affine étale scheme localization

In Situation 79.15.3, if the source and target are also flat and locally of
finite presentation and `U` is affine, the localization of Lemma 79.15.9 may
be taken to be an affine scheme étale over `U`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

/- Lemma 79.15.12: in Situation 79.15.3, if `s` and `t` are also flat and
locally of finite presentation and `U` is affine, then there exist an affine
scheme `U'` over `S`, an étale morphism `g : U' ⟶ U`, and a point `u'` of
`U'` lying over `u` with `IsIso (g.left.residueFieldMap u')` such that the
restriction `R' = R|_{U'}` of `R` to `U'` is split over `u'`. -/

/- There exist an affine scheme `U'` over `S`, an étale morphism `U' ⟶ U`,
and a `Spec(κ(u))`-point of `U'` lying over `u` at which the restriction of
`R` is split. Equality of residue fields is encoded by the domain
`Spec(κ(u))`. -/

end AlgebraicGeometry.GroupoidScheme
