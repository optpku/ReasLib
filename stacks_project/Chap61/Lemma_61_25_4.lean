/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.TopologicalInvariance
import StacksCheckRecall

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory

universe u

/- Lemma 61.25.4 (1): if `i : Z ⟶ X` is an integral universally injective
surjective morphism of schemes (equivalently a universal homeomorphism,
Morphisms Lemma 29.45.5 / 04DF), then the small pro-étale direct image
`(smallProetalePullback i).sheafPushforwardContinuous` is an equivalence of
Type-valued sheaf categories. -/

/- Lemma 61.25.4 (2): if `i : Z ⟶ X` is an integral universally injective
surjective morphism of schemes (equivalently a universal homeomorphism,
Morphisms Lemma 29.45.5 / 04DF), then the small pro-étale inverse image
`(smallProetalePullback i).sheafPullback` is an equivalence of Type-valued
sheaf categories, quasi-inverse to the direct image. -/

/- The adjunction unit identifies the identity with inverse image followed by
direct image on the small pro-étale topos of `X`. -/

/- The adjunction counit identifies direct image followed by inverse image
with the identity on the small pro-étale topos of `Z`. -/

