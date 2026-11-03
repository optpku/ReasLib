/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Injective.Baer.Functorial
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

namespace ModuleCat

variable (R : Type u) [Ring R]

/- Lemma 19.2.7 (1): `M ↦ Baer.step R M` is functorial and the canonical maps into the
Baer steps form a natural transformation. -/

/- Lemma 19.2.7 (2): every canonical map into a Baer step is injective. -/

/- Lemma 19.2.7 (3): every map from an ideal to `M` extends to a map from `R` into the Baer
step, compatibly with the canonical inclusion of `M`. -/

end ModuleCat
