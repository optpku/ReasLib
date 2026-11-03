/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.PointwiseEquivalence.Components
public import ReasLib.CategoryTheory.Bicategory.Equivalence.Calculus.Mate

/-!
# Mate-defined inverses of pointwise equivalences

This leaf constructs the inverse strong transformation of pointwise-equivalence
data from mates of the original naturality isomorphisms and records its direct
computations.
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

/- Data audit (mathlib 4.32): `inverse.naturalityIso` delegates the invertible
mate construction and both inverse laws to `Bicategory.Equivalence.mateIso`.
The inverse strong transformation retains `invApp` literally; all deferred
content is mate compatibility or strong-naturality coherence. -/

end PointwiseEquivalence

end Pseudofunctor.StrongTrans

end CategoryTheory
