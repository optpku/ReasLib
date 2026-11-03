/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.LowLength.Nonexistence
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 13.41.3

The positive low-length assertions and the two lengthwise non-universality assertions are neutral
finite-Postnikov-system API. The shared predicates keep ambient-category quantification out of
downstream statements.
-/

@[stacks 0D81] #check @CategoryTheory.PostnikovSystem.ExistsAtLength

@[stacks 0D81] #check @CategoryTheory.PostnikovSystem.Morphism.ExtendsAtLength

