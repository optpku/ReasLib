/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.PullbackAdjunction
public import ReasLib.RingTheory.Pullback.Surjective
public import ReasLib.Algebra.Category.ModuleCat.FiniteProjective
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite projective modules over a surjective ring pullback

The canonical base-change functor restricts to finite projective modules and is an equivalence
onto pullback triples whose two components are finite projective.

@stack 0D2J
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

universe u

noncomputable section

namespace CategoryTheory.ModuleCat.Pullback.FiniteProjective

variable {B A A' : Type u} [CommRing B] [CommRing A] [CommRing A']
variable (S : SurjectiveRingPullbackSituation B A A')

/-- The object property on pullback-module triples requiring both components to be finite
projective. -/
@[stacks 0D2J "componentwise finite-projective pullback modules"]
def property : ObjectProperty (Pullback.Category S.toA S.fromAprime) :=
  fun X => ModuleCat.finiteProjective B X.fst ∧ ModuleCat.finiteProjective A' X.snd

/-- The full subcategory of pullback-module triples with finite-projective components. -/
@[stacks 0D2J "finite-projective pullback module category"]
abbrev Category := (property S).FullSubcategory

end CategoryTheory.ModuleCat.Pullback.FiniteProjective
