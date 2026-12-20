/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import ReasLib.RingTheory.Localization.Away.Relative
public import ReasLib.RingTheory.RingHom.Quotient
public import ReasLib.Algebra.Homology.DerivedCategory.NilpotentLift

/-!
# Flat lifts after inverting an element, and comparison along cartesian squares

Principal localization gives a local relative-flat liftability condition.
For cartesian diagrams of nilpotent ring quotients, this condition compares
relative-flat liftability before and after extending scalars.
-/

@[expose] public section

open CategoryTheory

universe u

namespace CategoryTheory.ModuleCat.NilpotentLift

/-- Existence of an `A'`-flat `Localization.Away g`-module lifting
`(ModuleCat.extendScalars (algebraMap P (Localization.Away (algebraMap P' P g)))).obj M`. -/
noncomputable def existsFlatLift_away (A' P' : Type u) {P : Type u}
    [CommRing A'] [CommRing P'] [CommRing P] [Algebra P' P] [Algebra A' P']
    (g : P') (M : ModuleCat.{u} P) : Prop :=
  -- Local instance justification (instance diamond): Relative.algebraMapAlgebra is deliberately non-global because a map-induced Localization.Away action can conflict with a native action when source and target coincide.
  letI : Algebra (Localization.Away g) (Localization.Away (algebraMap P' P g)) :=
    Localization.Away.Relative.algebraMapAlgebra g
  existsFlatLift A' (Localization.Away g)
    ((ModuleCat.extendScalars (algebraMap P (Localization.Away (algebraMap P' P g)))).obj M)

/-- Unfolding of `existsFlatLift_away` to `existsFlatLift` after inverting `g`. -/
theorem existsFlatLift_away_iff (A' P' : Type u) {P : Type u}
    [CommRing A'] [CommRing P'] [CommRing P] [Algebra P' P] [Algebra A' P']
    (g : P') (M : ModuleCat.{u} P) :
    existsFlatLift_away A' P' g M ↔
      -- Local instance justification (instance diamond): Relative.algebraMapAlgebra is deliberately non-global because a map-induced Localization.Away action can conflict with a native action when source and target coincide.
      letI : Algebra (Localization.Away g) (Localization.Away (algebraMap P' P g)) :=
        Localization.Away.Relative.algebraMapAlgebra g
      existsFlatLift A' (Localization.Away g)
        ((ModuleCat.extendScalars (algebraMap P (Localization.Away (algebraMap P' P g)))).obj M) :=
  Iff.rfl

end CategoryTheory.ModuleCat.NilpotentLift

end
