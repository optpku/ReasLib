/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Injective.Prime
import StacksCheckRecall

@[expose] public section

universe u v

/- Lemma 47.5.7 (1): An injective hull of `R ⧸ p`, for a prime ideal `p`, is
indecomposable. -/

/- Lemma 47.5.7 (2): An injective hull of `R ⧸ p` extends along the canonical
embedding into `p.ResidueField` to an injective hull of `p.ResidueField`. -/

/- Lemma 47.5.7 (3): After identifying `E` with its localization at `p`, it is
an injective hull of `p.ResidueField` over `Localization.AtPrime p`, compatibly
with the original hull embedding. -/

