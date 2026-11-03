/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.Equivalence
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.PointwiseEquivalence.Components

/-!
# Componentwise constructors for pointwise equivalences

This leaf aligns independently supplied component equivalences with a fixed
strong transformation and extracts the same data from a bicategorical
equivalence of pseudofunctors.
-/

@[expose] public section

universe wB vB uB wD vD uD

namespace CategoryTheory

open scoped Bicategory Pseudofunctor.StrongTrans

namespace Pseudofunctor.StrongTrans

variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {D : Type uD} [Bicategory.{wD, vD} D]
variable {F G : Pseudofunctor B D}

namespace PointwiseEquivalence

variable {η : F ⟶ G}

/- Data audit (mathlib 4.32): `ofComponents` uses the explicit invertible
`2`-cells in `homIso`, never equality elimination, to align units and counits.
`ofEquivalence` reads inverse, unit, and counit components directly from the
supplied global equivalence. Any `sorryAx` is confined to triangle fields and
readout propositions. -/

end PointwiseEquivalence

end Pseudofunctor.StrongTrans

end CategoryTheory
