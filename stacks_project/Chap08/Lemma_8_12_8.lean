/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Pushforward.Hom.Fibered.Equivalence
public import ReasLib.CategoryTheory.Fibered.Pushforward.Map.TwoCell
import StacksCheckRecall

@[expose] public section

namespace CategoryTheory

/- Lemma 8.12.8 (04WI): the canonical pushforward-pullback Hom functor is an equivalence. The
universe-polymorphic cartesian Hom functor is the reusable owner. -/

/- The fixed-owner functor and its equivalence instance are application-facing companions. -/

/- The reusable inversion-choice hierarchy and its Hom-functor actions. -/
#check @Functor.Pushforward.InversionChoice

#check @Functor.Pushforward.map.ofInversionChoice

/- Projection-level strong-cartesianness criteria used by the Hom equivalence. -/

end CategoryTheory
