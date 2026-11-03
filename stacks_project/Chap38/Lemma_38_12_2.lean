/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Devissage.Complete.Decomposition
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CommRingCat
open scoped DirectSum

universe u

/- Lemma 38.12.2: after one principal localization away from `r`, a finitely presented
`S`-module flat over `R` and equipped with a complete dévissage decomposes, as an
`R`-module, into the localized stage algebras with their dévissage multiplicities.
Each localized stage algebra is smooth over `Localization.Away f` with geometrically
irreducible fibres, and the localized module is projective over `Localization.Away f`. -/

