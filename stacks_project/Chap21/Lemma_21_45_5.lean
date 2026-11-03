/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.PseudoCoherent.Tensor
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 21.45.5

Pseudo-coherence under the canonical structure-sheaf derived tensor product is owned in
`RingedSite.Hom.ModuleDerived`.  This source entry checks both clauses of the Stacks lemma against
that shared API.
-/

open CategoryTheory RingedSite.Hom
open scoped CategoryTheory.DerivedCategory.DerivedTensor

noncomputable section

universe u v w

-- Local instance justification (defeq pin): use the standard derived category and canonical
-- totalization of the structure-sheaf module tensor, matching the shared owner.
attribute [local instance] HasDerivedCategory.standard

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {O : Sheaf J CommRingCat.{w}} [UnivLE.{max u v, w}]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/- Lemma 21.45.5 (1) (09J9): bounded pseudo-coherence degrees add under derived tensor product. -/

/- Lemma 21.45.5 (2) (09J9): the derived tensor product of pseudo-coherent objects is
pseudo-coherent. -/

end
