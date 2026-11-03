/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.UpperShriek.Preservation
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.ObjectProperty
open DerivedCategory.TStructure

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.UpperShriek

variable {R A : Type u} [CommRing R] [CommRing A]
  [IsNoetherianRing R] [IsNoetherianRing A]

/- Lemma 47.24.2 (1): upper-shriek preserves bounded-below derived objects. -/

/- Lemma 47.24.2 (2): upper-shriek preserves bounded-below objects with finite cohomology. -/

/- Lemma 47.24.2 (3): perfect upper-shriek preserves bounded-above objects. -/

/- Lemma 47.24.2 (4): perfect upper-shriek preserves bounded-above finite-cohomology objects. -/

/- Lemma 47.24.2 (5): perfect upper-shriek preserves bounded finite-cohomology objects. -/

end CategoryTheory.ModuleCat.UpperShriek
