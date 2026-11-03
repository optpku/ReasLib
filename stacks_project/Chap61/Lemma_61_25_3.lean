/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.ClosedImmersion
import StacksCheckRecall

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory CategoryTheory.Limits

universe u

/- Lemma 61.25.3 (1): if `i : Z ⟶ X` is a closed immersion of schemes, then
the small pro-étale inverse image `(smallProetalePullback i).sheafPullback`
preserves limits of Type-valued sheaves. -/

/- Lemma 61.25.3 (2): if `i : Z ⟶ X` is a closed immersion of schemes, then
the small pro-étale direct image
`(smallProetalePullback i).sheafPushforwardContinuous` is fully faithful on
Type-valued sheaves. -/

/- Lemma 61.25.3 (3): if `i : Z ⟶ X` is a closed immersion of schemes, then
the adjunction counit identifies direct image followed by inverse image with
the identity on Type-valued sheaves on the small pro-étale topos of `Z`. -/

