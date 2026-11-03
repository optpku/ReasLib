/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Compact
import StacksCheckRecall

@[expose] public section

/- Lemma 20.53.2 (09J7) (1): a perfect object is compact relative to ambient coproducts whose
coproduct object is bounded below. -/

/- Lemma 20.53.2 (09J7) (2): under finite module-cohomological dimension, every perfect object
is compact in the ambient derived category. -/

#check @CategoryTheory.IsCompactObjectOn

