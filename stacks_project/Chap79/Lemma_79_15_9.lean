/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.Splitting.SchemeLocalization
public import stacks_project.Chap79.Lemma_79_15_6_Existence_of_splitting
import StacksCheckRecall

/-!
# Existence of a splitting after a separated étale localization by a scheme

In Situation 79.15.3, if the source and target are also flat and locally of
finite presentation, there exist a scheme `U'`, a separated étale morphism
`U' ⟶ U`, and a point `u'` of `U'` lying over `u` with `κ(u) = κ(u')` such
that the restriction of `R` to `U'` is split over `u'`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits AlgebraicSpace

universe u

noncomputable section

namespace AlgebraicGeometry.GroupoidScheme

/- Lemma 79.15.9: in Situation 79.15.3, if `s` and `t` are also flat and
locally of finite presentation, then there exists a scheme `U'`, a separated
étale morphism `U' ⟶ U`, and a point `u'` of `U'` lying over `u` with
`κ(u) = κ(u')` such that the restriction `R'` of `R` to `U'` is split over
`u'`. -/

end AlgebraicGeometry.GroupoidScheme
