/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.CategoryTheory.Filtration.Trace

@[expose] public section

open CategoryTheory CategoryTheory.Limits FilteredObject ModuleCat Ring
open FilteredObject.Finite
open scoped FilteredObject.Finite Ring ZeroObject

universe u v

variable {Λ : Type u} [Ring Λ]

/- Lemma 64.11.2. The trace of a filtered finite-projective endomorphism is the
sum of its associated graded traces. -/

