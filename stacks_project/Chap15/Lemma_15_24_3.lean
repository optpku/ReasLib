/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Module.ContentIdeal.Map.Local

/-!
# Lemma 15.24.3

The local closed-fiber criterion is recalled together with its universally
injective core.

@stack 0ASC
-/

@[expose] public section

universe u v w

/- Lemma 15.24.3: a map of flat modules over a local ring preserves content
ideals when its reduction modulo the maximal ideal is injective. -/

/- Tensor-stable injectivity gives the general transport API. -/

