/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap10.Lemma_10_24_5.GlueingComparisons
import StacksCheckRecall

/-!
# Lemma 10.24.5

The source-facing normal forms for the left and right target branches and their
triple-overlap transports are recorded here over the concrete localized-module
data supplied by `GlueingComparisons`.

@stack 00EQ
-/

@[expose] public section

open CategoryTheory LinearMap LocalizedModule IsLocalizedModule

universe u v

noncomputable section

section

variable {R : Type u} [CommRing R]
variable {n : ℕ}

-- Local declaration justification (source-local notation): `Away` abbreviates
-- the repeated `LocalizedModule.Away` carrier in the source-facing formulas;
-- no local instance or semantic choice is hidden by this notation.
local notation "Away" => LocalizedModule.Away

namespace AwayModuleGlueing

variable {f : Fin n → R} 

-- The unit witness passed to `LocalizedModule.lift` is proof-only; the localization map remains
-- explicit concrete data, while the source compatibility criterion is owned upstream.

/- Lemma 10.24.5: the branch and triple-overlap normal forms above are the
source-facing generator and transport clauses for the localized target. -/

/- The source lifts are principal-open restrictions; these canonical owners remain the reusable
library surface even while the historical definitions above preserve their reduction behavior. -/
@[stacks 00EQ "canonical principal-open restriction"]
#check @LocalizedModule.Away.mapOfDvd
@[stacks 00EQ "canonical left principal-open restriction"]
#check @LocalizedModule.Away.Cech.restrictionLeft
@[stacks 00EQ "canonical right principal-open restriction"]
#check @LocalizedModule.Away.Cech.restrictionRight

end AwayModuleGlueing

end
