/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Morphism.SchemeTheoreticImage.Flat
import StacksCheckRecall

open CategoryTheory Limits
open AlgebraicGeometry

universe u

/- Lemma 29.25.16: if `f : X ⟶ Y` is flat and `g : V ⟶ Y` is quasi-compact, then the
scheme-theoretic image of `pullback.snd g f` is the inverse image of the
scheme-theoretic image of `g`. -/

