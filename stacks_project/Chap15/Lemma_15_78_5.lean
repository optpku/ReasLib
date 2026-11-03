/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.Fiberwise
import StacksCheckRecall

/-!
# Lemma 15.78.5 (068X)

@stack 068X

The fiberwise global-dimension perfectness criterion is owned by the derived-category
perfectness leaf. This Chapter file is its direct official-label recall.
-/

@[expose] public section

/- Lemma 15.78.5 (068X): uniformly bounded fiber global dimension shifts the target
Tor-amplitude and implies perfectness. -/

#check @HasGlobalDimensionLE

