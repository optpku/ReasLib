/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Injective.ResidueField
import StacksCheckRecall

@[expose] public section

universe u v w

/- Lemma 47.7.2: If `E` is an injective hull of the residue field of the local ring
`R`, then an `IsLocalRing.maximalIdeal R`-power torsion module whose submodule killed by
the maximal ideal has dimension `n` embeds in `Fin n → E`. -/

