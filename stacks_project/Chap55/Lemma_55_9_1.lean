/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Basic
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Regular
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve
public import ReasLib.AlgebraicGeometry.Scheme.SpecialFiber

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
variable (C : SchemeOverField K) [Curve C] [Smooth C.hom] 

variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
variable [Flat f] [FiniteType f] [IsProper f] [Scheme.Regular X]

variable (i : irreducibleComponents (f.fiber (IsLocalRing.closedPoint R)))

/- Lemma 55.9.1 (1): the special fibre of a regular model of a smooth curve over the
fraction field of a discrete valuation ring is an effective Cartier divisor. -/

/- Lemma 55.9.1 (2): every reduced irreducible component of the special fibre of a regular
model is an effective Cartier divisor on the total space. -/

/- Lemma 55.9.1 (3): the special fibre is the sum of its reduced irreducible components,
weighted by their multiplicities. -/

/- Lemma 55.9.1 (4): the invertible sheaf associated to the special fibre of a regular model
is isomorphic to the structure sheaf. -/

end AlgebraicGeometry.Scheme.Hom
