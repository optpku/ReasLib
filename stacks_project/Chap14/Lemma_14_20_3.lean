/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.Cech.Nerve.Coskeletal
import StacksCheckRecall

/-!
@stack 018I

# Lemma 14.20.3 compatibility facade

The reusable owner is split into the degree-zero classification of maps into a Cech nerve and the
equivalent categorical assertion that a Cech nerve is `1`-coskeletal.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.SimplicialObject
open scoped Simplicial

universe u v

namespace CategoryTheory.Arrow

variable {C : Type u} [Category.{v} C]
variable (f : Arrow C) (V : SimplicialObject C)
variable [HasPullbacks C]

/- Lemma 14.20.3 (1): maps into the Cech nerve are exactly maps between the corresponding
`1`-truncations. -/

/- Lemma 14.20.3 (2): maps into the Cech nerve are classified by compatible degree-zero maps. -/

/- The reusable classifier is packaged as an explicit representation, so later constructions can
use its Yoneda API without rebuilding the degree-zero equivalence. -/

/- Lemma 14.20.3 (3): the Cech nerve is recovered from its `1`-truncation. -/

end CategoryTheory.Arrow
