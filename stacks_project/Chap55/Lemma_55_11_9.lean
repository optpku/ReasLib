/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import stacks_project.Chap53.Lemma_53_18_2
public import stacks_project.Chap55.Definition_55_3_11_TopologicalGenus
public import stacks_project.Chap55.Lemma_55_11_3
public import ReasLib.AlgebraicGeometry.Scheme.Model.SpecialFiberDimension
public import ReasLib.AlgebraicGeometry.Scheme.SpecialFiber.GenusBound

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Hom CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

variable (R K : Type u) [hCommRing : CommRing R] [hDomain : IsDomain R]
  [hDVR : IsDiscreteValuationRing R]
variable [hField : Field K] [hAlgebra : Algebra R K] [hFractionRing : IsFractionRing R K]
variable (π : R) (hπ : Irreducible π)
variable (C : SchemeOverField K) [hCurve : Curve C] [hSmooth : Smooth C.hom]

variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
variable [hFlat : Flat f] [hFiniteType : Scheme.Hom.FiniteType f]
  [hProper : IsProper f] [hRegular : Scheme.Regular X]

section ModelDimension

variable (n : ℕ)
variable (components : Fin n ≃ irreducibleComponents (f.fiber (IsLocalRing.closedPoint R)))

end ModelDimension

/- Lemma 55.11.9: in Situation 55.9.3, a smooth rational point on the special
fibre implies that the degree-one structure-sheaf cohomology dimension of its
reduction bounds the sum of its topological and geometric genera. -/

