/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.InverseImage.Comparison
import StacksCheckRecall

@[expose] public section

namespace CategoryTheory

/- Lemma 8.12.12 (1) (tag 04WS): the neutral owner constructs a heterogeneous cartesian
comparison directly from pushforward projection and comparison data.  Its inverse-image
specialization is an equivalence under the invariant form of Sites, Lemma 7.21.8. -/

/- The fixed-universe bundled morphism is the source-facing canonical comparison; the neutral
heterogeneous specialization remains available as a companion for universe-polymorphic consumers. -/

/- Lemma 8.12.12 (2) (tag 04WS): for two chosen inverse-image stacks, inverse image canonically
induces an equivalence of their heterogeneous cartesian Hom categories.  The quasi-inverse of the
forward pushforward Hom equivalence is selected inside the shared owner. -/

/- The explicit-choice heterogeneous API remains available when a consumer must control or
compare the selected quasi-inverse. -/

/- A coherent choice for all objects and Hom categories upgrades the pointwise construction to a
global pseudofunctor.  Its local-equivalence theorem is stronger coherence data, not the main
source-facing content of clause (2). -/

/- The fixed-universe direct presentation remains available to consumers already holding a
pushforward inversion family and a stackification quasi-inverse. -/

/- The Hom-equivalence presentation remains available under a distinct name when a consumer
already owns a quasi-inverse of the forward Hom functor. -/

end CategoryTheory
