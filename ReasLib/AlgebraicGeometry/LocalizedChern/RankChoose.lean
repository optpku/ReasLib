/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocalizedChern.GlobalProducer
public import ReasLib.AlgebraicGeometry.LocalizedChern.Deformation
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Composition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Triangulated
public import ReasLib.AlgebraicGeometry.LocalizedChern.ClosedCover.Constructed
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Derived.VirtualRank
public import ReasLib.AlgebraicGeometry.BivariantClass.PushforwardComp

/-!
# Virtual rank and binomial coefficients for localized Chern classes

This module gathers the virtual-rank setting for derived Chern classes, including
fiber Euler characteristics, rank decomposition, and binomial coefficients. It
re-exports graph deformation and closed-cover cap descent, together with
composition of derived pullbacks, their triangulated structure, and the
bivariant interfaces for composition and proper pushforward.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
universe u

namespace AlgebraicGeometry.LocalizedChern

variable {S : Scheme.{u}} [UniversallyCatenary S] {δ : S → ℤ} [IsDimensionFunction δ]
  {X : Over S} [LocallyOfFiniteType X.hom] {Z : Scheme.{u}}
  (i : Z ⟶ X.left) [IsClosedImmersion i]
  (E : RingedSpace.ModuleDerived X.left.toRingedSpace)

-- Local declaration justification (metaprogramming implementation): expose the private
-- vanishing proof to the Prop-valued descent law of the public construction.

-- Local declaration justification (metaprogramming implementation): the exposed
-- quotient construction refers to its private Prop-valued vanishing law.

-- Local declaration justification (metaprogramming implementation): the exposed
-- quotient construction refers to its private Prop-valued vanishing law.

end AlgebraicGeometry.LocalizedChern
