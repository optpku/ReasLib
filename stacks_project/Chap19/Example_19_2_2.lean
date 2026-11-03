/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Limits.Colimit.Representable.Counterexamples.RankCollapse
import StacksCheckRecall

@[expose] public section

/-!
# Collapsed Initial Segments and Representable Colimits

The rank-collapse system and its generic noninjectivity criterion are owned by ReasLib. This file
records their specialization to the natural-number system of the source example.
-/

open CategoryTheory Opposite

namespace CategoryTheory.Limits.Types.RankCollapse.Nat

/- Example 19.2.2 (05NQ): the colimit of the natural-number rank-collapse system is a
one-point type. -/

/- Example 19.2.2 (05NQ): the natural-number projection and zero-constant maps remain distinct
in the represented-Hom colimit. -/

/- Example 19.2.2 (05NQ): those classes have the same image under the representable-colimit
comparison. -/

/- Example 19.2.2 (05NQ): hence the representable-colimit comparison for the natural-number
rank-collapse system is not injective. -/

end CategoryTheory.Limits.Types.RankCollapse.Nat
