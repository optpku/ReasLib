/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Injective.MaximalIdeal
import StacksCheckRecall

@[expose] public section

universe u v

/- Lemma 47.7.3 (1): If `E` is an injective hull of the residue field of a
Noetherian local ring `R`, then the submodules of `E` annihilated by positive powers
of `IsLocalRing.maximalIdeal R` exhaust `E`. -/

/- Lemma 47.7.3 (2): For every positive `n`, the submodule
`E[(IsLocalRing.maximalIdeal R) ^ n]`, equipped with its canonical
`R ⨸ (IsLocalRing.maximalIdeal R) ^ n`-module structure, is an injective hull of
the residue field over that quotient ring. -/

