/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.Ideal.Span
public import ReasLib.Algebra.Category.Ring.Sheaf.LocallyRinged
import Mathlib.Tactic.CrossRefAttribute

/-!
# Sectionwise criteria for local unit dichotomy

The reusable datum is the binary factorization morphism of underlying type-valued sheaves.  Its
local surjectivity and the finite unit-ideal cover condition are equivalent views of local unit
dichotomy.
-/

@[expose] public section

open CategoryTheory Limits Opposite

noncomputable section

universe u v

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget CommRingCat.{max u v})]
variable [HasWeakSheafify J (Type (max u v))]

/-- Type-valued sheaves on a site have the canonical binary coproducts inherited from
type-valued presheaves. -/
instance hasBinaryCoproducts :
    HasColimitsOfShape (Discrete WalkingPair) (Sheaf J (Type (max u v))) :=
  Sheaf.instHasColimitsOfShape

/-- Every finite nonempty family of sections generating the unit ideal locally contains a unit. -/
def FiniteUnitIdealCover (𝒪 : Sheaf J CommRingCat.{max u v}) : Prop :=
  ∀ (U : C) (s : Set (𝒪.obj.obj (op U))), s.Finite → s.Nonempty → Ideal.span s = ⊤ →
    ∃ S : J.Cover U, ∀ I : S.Arrow,
      ∃ g ∈ s, IsUnit ((𝒪.obj.map I.f.op).hom g)

-- The objectwise branch maps are explicit; `sorryAx` is confined to their naturality laws.

end CategoryTheory.Sheaf
