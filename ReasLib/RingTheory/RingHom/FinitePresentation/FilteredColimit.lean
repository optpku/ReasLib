/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.Ring.FinitePresentation
public import Mathlib.Data.List.TFAE
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite presentation and filtered colimits

This leaf records the reusable categorical characterization of finitely
presented commutative-ring maps.  Mathlib owns the forward preservation
theorem; the converse and the stagewise factorization formulation belong here
because they are useful independently of the Chapter 10 presentation.

@stack 00QO
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

universe u

namespace RingHom.FinitePresentation

variable {R S : Type u} [CommRing R] [CommRing S]

/-- Stacks `00QO`: every morphism from the `R`-algebra presented by `f` to a
filtered colimit of `R`-algebras factors through one stage. -/
@[stacks 00QO "filtered-colimit factorization"]
def filteredColimitFactorization (f : R →+* S) : Prop :=
  ∀ {J : Type u} [Category.{u} J] [IsFiltered J]
    (F : J ⥤ Under (CommRingCat.of R)) (c : Cocone F) (_ : IsColimit c)
    (g : Under.mk (CommRingCat.ofHom f) ⟶ c.pt),
      ∃ (j : J) (g' : Under.mk (CommRingCat.ofHom f) ⟶ F.obj j),
        g = g' ≫ c.ι.app j

end RingHom.FinitePresentation
