/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.SchemeTheoreticImage.FiniteNeighborhood
import StacksCheckRecall

open CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Lemma 37.44.3: the canonical scheme-theoretic image of `h` supplies the closed
subscheme through `h.imageι`, while `h.toImage` supplies the factorization. Over
an open neighbourhood of `s`, this image is finite over the neighbourhood. -/

