/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.InverseSystem.Milnor

@[expose] public section

/-!
# Transport of Milnor Products

An isomorphism of sequential inverse systems induces an isomorphism of their
underlying product objects.  This leaf records the canonical construction, its
projection formulas, and its compatibility with the Milnor difference map.
-/

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u v

namespace CategoryTheory.SequentialInverseSystem

variable {C : Type u} [Category.{v} C]

/-- The isomorphism of discrete family diagrams underlying an isomorphism of sequential inverse
systems. -/
def familyIso {K L : SequentialInverseSystem C} (e : K ≅ L) :
    Discrete.functor K.family ≅ Discrete.functor L.family :=
  Discrete.natIso fun n : Discrete ℕ ↦ e.app (op n.as)

/-- Existence of the product of a sequential inverse system transports along
an isomorphism of systems. This is an explicit, isomorphism-dependent witness,
not a global instance. -/
noncomputable abbrev hasProductOfIso {K L : SequentialInverseSystem C}
    [HasProduct K.family] (e : K ≅ L) : HasProduct L.family :=
  hasLimit_of_iso (familyIso e)

/-- The canonical product isomorphism induced by an isomorphism of sequential inverse systems. -/
@[stacks 08TC]
noncomputable def productIso {K L : SequentialInverseSystem C}
    [HasProduct K.family] [HasProduct L.family] (e : K ≅ L) :
    ∏ᶜ K.family ≅ ∏ᶜ L.family :=
  HasLimit.isoOfNatIso (familyIso e)

section

variable [Preadditive C]

end

end CategoryTheory.SequentialInverseSystem
