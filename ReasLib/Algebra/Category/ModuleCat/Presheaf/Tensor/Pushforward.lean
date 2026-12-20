/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.PushforwardZeroMonoidal
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Tensor.Restriction
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Tensor products and pushforward for module presheaves

Pushforward along a morphism of commutative-ring presheaves is the composite of
precomposition, which is strong monoidal, and restriction of scalars, which is lax monoidal.
This file owns that composite structure and its basic comparison formulas.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal

noncomputable section

universe u uC vC uD vD

namespace PresheafOfModules.Pushforward

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable (F : C ⥤ D)
variable {O : Cᵒᵖ ⥤ CommRingCat.{u}} {O' : Dᵒᵖ ⥤ CommRingCat.{u}}
variable (b : O ⟶ F.op ⋙ O')

/-- The underlying morphism of ring presheaves defining module pushforward. -/
abbrev ringMap : ringPresheaf O ⟶ F.op ⋙ ringPresheaf O' :=
  PresheafOfModules.presheafStructureMap b

/-- The pointwise monoidal structure over a precomposed commutative-ring presheaf.
This instance is a definitional presentation bridge for typeclass search. -/
noncomputable instance precompMonoidalCategory :
    MonoidalCategory (PresheafOfModules.{u} (F.op ⋙ ringPresheaf O')) :=
  PresheafOfModulesOfCommRing.monoidalCategory (R := F.op ⋙ O')

/-- Precomposition of module presheaves uses Mathlib's canonical strong-monoidal structure. -/
noncomputable instance pushforwardZeroMonoidal :
    (PresheafOfModules.pushforward₀.{u} F (ringPresheaf O')).Monoidal :=
  (inferInstance : (PresheafOfModules.pushforward₀OfCommRingCat.{u} F O').Monoidal)

end PresheafOfModules.Pushforward
