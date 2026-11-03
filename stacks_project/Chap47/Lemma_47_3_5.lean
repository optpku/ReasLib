/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Injective.Essential
import StacksCheckRecall

@[expose] public section

universe u v

/- Lemma 47.3.5 (1): A submodule `E` of an injective `R`-module `I` is injective if
and only if every submodule `E'` of `I` containing `E` in which `E` is essential is
equal to `E`. -/

/- Lemma 47.3.5 (2): An `R`-module is injective if and only if every injective
linear map from it whose range is essential is surjective. -/

