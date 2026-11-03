/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.OpenComplement

@[expose] public section

/-!
# Lemma 33.38.3 canonical checks

Both conclusions are owned by the scheme open-complement Picard API.
-/

open AlgebraicGeometry CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

universe u

/- Lemma 33.38.3 (1): a retrocompact open with discrete, Noetherian,
at-most-one-dimensional complement is the nonvanishing open of a section of
an invertible scheme module. -/

/- Lemma 33.38.3 (2): restriction to a retrocompact open with discrete,
Noetherian, at-most-one-dimensional complement is surjective on Picard
groups. -/

