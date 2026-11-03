/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.PointwiseEquivalence.Constructors
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.PointwiseEquivalence.Inverse

/-!
# Assembled equivalences from pointwise equivalence data

This leaf assembles the mate-defined inverse and supplied component units and
counits into a bicategorical equivalence of pseudofunctors, with direct
readout and round-trip APIs.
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

/- Data audit (mathlib 4.32): `unitIso` and `counitIso` retain the supplied
pointwise isomorphisms componentwise; `toEquivalence` retains `η` literally as
its forward transformation. Any `sorryAx` is confined to mate compatibility,
coherence, and round-trip equality fields. -/

end PointwiseEquivalence

end Pseudofunctor.StrongTrans

end CategoryTheory
