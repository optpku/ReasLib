/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Integral.Dimension
import StacksCheckRecall

@[expose] public section

universe u v

/- Lemma 29.44.9: an integral morphism of schemes does not increase topological Krull
dimension; if it is surjective, then it preserves topological Krull dimension. -/

/- The surjective clause of the dimension comparison. -/

