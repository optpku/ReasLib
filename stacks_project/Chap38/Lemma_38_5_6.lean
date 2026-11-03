/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.CompleteDevissage.StandardShrinking.Existence
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

open AlgebraicGeometry Scheme.Modules

/- Lemma 38.5.6 (1): restricting to a prescribed standard-open neighbourhood
of the base point gives a standard shrinking whose source and all stage opens
are the corresponding inverse images. -/

/- Lemma 38.5.6 (2): a standard-open neighbourhood of the terminal model
point becomes the terminal model open after restriction over the resulting
common base. -/

/- Lemma 38.5.6 (3): every open neighbourhood of the distinguished source
point contains the source open of a standard shrinking. -/

