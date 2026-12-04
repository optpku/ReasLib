/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Nat.Derived
public import ReasLib.Algebra.Homology.Embedding.Functor
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Adjunction.Complex
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.BaseChange
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Perfect
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pullback.Composition.KFlat
public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.Map
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.ExteriorPower.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Pushforward.Perfect.FlatCoefficients
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Differentials
public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# The direct image square for relative de Rham theory

For a scheme morphism `f : X ⟶ S`, `DerivedPushforward.pushforwardSquare f`
uses `f` twice and the identity of `S` twice to form the commutative square
used for direct image on the de Rham coefficient sheaves. The imports provide
the setting for derived base change and for relative differentials of smooth
morphisms.
-/

@[expose] public section

open CategoryTheory ComplexShape
open AlgebraicGeometry
open RingedSite.Hom
open RingedSite.Hom.DerivedAdjunction
open RingedSite.Hom.DerivedBaseChange
open RingedSite.Hom.ModuleDerived
open RingedSpace.ModuleDerived.Cohomology
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham.DerivedPushforward

-- Local instance justification (defeq pin): align the coefficient-site derived categories with the canonical localization used by `derivedComplex` and the total-derived counit.

/-- The square whose coefficient morphism is direct image along a scheme morphism. -/
noncomputable abbrev pushforwardSquare {X S : Scheme.{u}} (f : X ⟶ S) :
    CommSq f f (𝟙 S) (𝟙 S) :=
  CommSq.mk rfl

end AlgebraicGeometry.Scheme.DeRham.DerivedPushforward
