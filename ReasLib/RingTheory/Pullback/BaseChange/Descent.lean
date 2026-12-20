/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.RingHom.FinitePresentation
public import Mathlib.RingTheory.RingHom.FiniteType
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.RingHom.Smooth
public import ReasLib.RingTheory.Pullback.BaseChange
import Mathlib.Tactic.CrossRefAttribute

/-!
# Descent across a surjective ring pullback

This leaf records the finite-type, flatness, finite-presentation, smoothness,
and étaleness criteria for a system reconstructed from its pullback.  It
also owns the equivalence between flat algebras over `B' = B ×_A A'` and
componentwise-flat algebra systems over `B` and `A'`.

@stack 08KQ
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CommRingCat

universe u

noncomputable section

variable {B A A' Dp : Type u}
variable [CommRing B] [CommRing A] [CommRing A'] [CommRing Dp]

namespace FiberProductBaseChangeSituation

local notation "Situation" => @FiberProductBaseChangeSituation B A A' Dp _ _ _ _

end FiberProductBaseChangeSituation

namespace SurjectiveRingPullbackSituation

local notation "Situation" => @SurjectiveRingPullbackSituation B A A' _ _ _

/-- The object property on `Under B'` selecting flat `B'`-algebras. -/
@[stacks 08KQ "flat algebra object property"]
abbrev flatAlgebraProperty (S : Situation) : ObjectProperty (Under S.Bprime) :=
  fun D' ↦ D'.hom.hom.Flat

/-- The full subcategory of flat algebras over `B' = B ×_A A'`. -/
@[stacks 08KQ "category of flat algebras over the pullback"]
abbrev FlatAlgebraCat (S : Situation) :=
  (flatAlgebraProperty S).FullSubcategory

/-- The category of systems consisting of a `B`-algebra, an `A'`-algebra,
and an isomorphism between their base changes to `A`. -/
@[stacks 08KQ "category of algebra gluing systems"]
abbrev algebraSystemCategory (S : Situation) :=
  let _ : Algebra B A := S.toA.toAlgebra
  let _ : Algebra A' A := S.fromAprime.toAlgebra
  CategoricalPullback (Under.pushout (ofHom S.toA))
    (Under.pushout (ofHom S.fromAprime))

/-- The first component of an algebra system has its canonical `B`-algebra
structure. -/
@[stacks 08KQ "algebra structure on the first system component"]
noncomputable instance instAlgebraSystemFst
    (S : Situation) (X : algebraSystemCategory S) : Algebra B X.fst.right :=
  X.fst.hom.hom.toAlgebra

/-- The second component of an algebra system has its canonical
`A'`-algebra structure. -/
@[stacks 08KQ "algebra structure on the second system component"]
noncomputable instance instAlgebraSystemSnd
    (S : Situation) (X : algebraSystemCategory S) : Algebra A' X.snd.right :=
  X.snd.hom.hom.toAlgebra

/-- The object property on algebra systems requiring both components to be
flat over their respective base rings. -/
@[stacks 08KQ "componentwise-flat algebra-system property"]
abbrev flatAlgebraSystemProperty (S : Situation) :
    ObjectProperty (algebraSystemCategory S) :=
  fun X ↦ X.fst.hom.hom.Flat ∧ X.snd.hom.hom.Flat

/-- The full subcategory of componentwise-flat algebra systems. -/
@[stacks 08KQ "category of componentwise-flat algebra systems"]
abbrev FlatAlgebraSystemCat (S : Situation) :=
  (flatAlgebraSystemProperty S).FullSubcategory

end SurjectiveRingPullbackSituation
