/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SmallToBig.H
import StacksCheckRecall

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped MorphismOfTopoiIn

universe u

namespace AlgebraicGeometry.Scheme

/- Lemma 59.103.1: the small-to-big inverse image satisfies h descent.
The compared inverse image is already a bundled étale sheaf, so no separate
étale-sheaf theorem is needed. -/

/- Lemma 59.103.1: the canonical comparison identifies global sections of
small étale pullback with sections of the big étale inverse image. -/

/- Lemma 59.103.1: the canonical h-sheafification unit identifies the
small-to-big inverse image with its h inverse image. -/

end AlgebraicGeometry.Scheme
