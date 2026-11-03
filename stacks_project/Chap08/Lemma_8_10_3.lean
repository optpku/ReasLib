/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.InheritedTopology.Morphism
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped MorphismOfTopoiIn

namespace CategoryTheory

/- Lemma 8.10.3 (06NW) (1): the total functor is continuous for the two inherited topologies. -/

/- Lemma 8.10.3 (06NW) (2): the total functor is cocontinuous for the two inherited
topologies. -/

/- Lemma 8.10.3 (06NW) (3): a cartesian functor between fibred categories over a common
site induces a morphism of the sheaf topoi for their inherited topologies. -/

/- Lemma 8.10.3 (06NW) (4): the pushforward of the induced morphism is the canonical
cocontinuous pushforward. -/

/- Lemma 8.10.3 (06NW) (5): the inverse image of the induced morphism is the
canonical cocontinuous pullback. -/

/- Lemma 8.10.3 (06NW) (6): the equality between the continuous and cocontinuous
inverse-image presentations is represented by an invertible natural comparison. -/

/- The comparison can be promoted to an isomorphism from explicitly supplied inverse data. -/

/- Lemma 8.10.3 (06NW) (7): the source's objectwise inverse-image formula is represented by a
deterministic natural comparison.  Its invertibility is Prop-valued; actual inverse data is
supplied explicitly by `ComparisonIso`. -/

/- The source's inverse-image identification is an invertible natural comparison, not a literal
equality of functors. -/

/- The underlying-presheaf form of the continuous inverse-image construction. -/
#check @Functor.sheafPushforwardContinuousCompSheafToPresheafIso

end CategoryTheory
