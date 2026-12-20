/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.PullbackAdjunction
public import ReasLib.RingTheory.Pullback.Surjective
public import ReasLib.Algebra.Category.ModuleCat.Flat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Flat modules over a surjective ring pullback

This file restricts the fibre-product module adjunction to the full subcategories of flat
modules.  The functors are explicit lifts of the shared base-change and right-adjoint owners;
only preservation, invertibility, and equivalence propositions remain proof obligations.

@stack 0D2I
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

universe u

noncomputable section

namespace CategoryTheory.ModuleCat.Pullback.Flat

variable {B A A' : Type u} [CommRing B] [CommRing A] [CommRing A']
variable (S : SurjectiveRingPullbackSituation B A A')

/-- The pullback-module property requiring flatness of both component modules. -/
@[stacks 0D2I "componentwise flat pullback modules"]
def property : ObjectProperty (Pullback.Category S.toA S.fromAprime) :=
  fun X ↦ Module.Flat B X.fst ∧ Module.Flat A' X.snd

/-- The full subcategory of pullback-module triples with flat components. -/
@[stacks 0D2I "componentwise flat pullback module category"]
abbrev Category := (property S).FullSubcategory

end CategoryTheory.ModuleCat.Pullback.Flat
