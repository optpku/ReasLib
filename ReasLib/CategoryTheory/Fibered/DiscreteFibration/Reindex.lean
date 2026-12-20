/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Basic
public import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# Intrinsic reindexing for discrete fibrations

The unique lift of a discrete fibration determines strict reindexing on standard fiber objects.
This file exposes its object, cartesian-arrow, uniqueness, identity, and composition API.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.IsDiscreteFibration

variable {C : Type u₁} [Category.{v₁} C]
variable {S : Type u₂} [Category.{v₂} S]

/-- The intrinsic reindexing object of `x` along `f`, obtained directly from the unique lift in a
discrete fibration. Unlike a general cleavage reindexing, this object is canonical by strict
uniqueness rather than merely canonical up to isomorphism. -/
@[stacks 0043 "intrinsic reindexing object"]
noncomputable def reindexObj
    (p : S ⥤ C) [Functor.IsDiscreteFibration p]
    {U V : C} (f : V ⟶ U) (x : p.Fiber U) :
    p.Fiber V :=
  let l := lift p (f ≫ eqToHom x.2.symm)
  ⟨l.domain, @IsHomLift.domain_eq _ _ _ _ p _ _ _ _ (f ≫ eqToHom x.2.symm) l.hom l.isHomLift⟩

/-- The intrinsic cartesian arrow from the reindexed object to the original fiber object. -/
@[stacks 0043 "intrinsic reindexing arrow"]
noncomputable def cartesianHom
    (p : S ⥤ C) [Functor.IsDiscreteFibration p]
    {U V : C} (f : V ⟶ U) (x : p.Fiber U) :
    (reindexObj p f x).1 ⟶ x.1 :=
  (lift p (f ≫ eqToHom x.2.symm)).hom

/- Axiom audit: `reindexObj` and `cartesianHom` project the domain and morphism of `lift`; their
non-`Prop` payload therefore depends only on `Classical.choice`. The fiber-membership witness of
`reindexObj` is the proved mathlib theorem `IsHomLift.domain_eq`. -/

/- Proof strategy: unfold `reindexObj`; the first projection is definitionally the lift domain. -/

/- Proof strategy: use the second projection of the standard fiber object `reindexObj p f x`. -/

/- Proof strategy: normalize the endpoint equality stored by `x`, then apply
`lift.isStronglyCartesian` to the same selected lift that defines `cartesianHom`. -/

/- Proof strategy: use the `IsHomLift` instance inherited from
`cartesianHom.isStronglyCartesian`. -/

/- Proof strategy: apply `IsHomLift.fac'` to `cartesianHom.isHomLift p f x`. -/

/- Proof strategy: transport `hφ` across the endpoint equality of `x`, package it as a
`Functor.HomLift`, and compare it with `lift p (f ≫ eqToHom x.2.symm)` using `lift.eq`. -/

/- Proof strategy: use equality of the two complete `Functor.HomLift` packages and eliminate the
resulting equality of their domain objects. -/

/- Proof strategy: compare the selected lift of the identity with the identity of `x.1`; strict
discreteness of the standard fiber also identifies the attached membership witnesses. -/

/- Proof strategy: the identity of `x.1` is a lift over `𝟙 U`; apply
`cartesianHom.eq_of_isHomLift` and identify its source using `reindexObj.id`. -/

/- Proof strategy: the composite of the two selected cartesian arrows is a lift of `g ≫ f`;
compare its complete lift package with the selected composite lift using `lift.eq`. -/

/- Proof strategy: the displayed composite is a lift of `g ≫ f`; apply
`cartesianHom.eq_of_isHomLift` and normalize its source with `reindexObj.comp`. -/

end CategoryTheory.Functor.IsDiscreteFibration
