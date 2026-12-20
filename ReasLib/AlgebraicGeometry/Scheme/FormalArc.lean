/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.Topology.JacobsonSpace
public import ReasLib.RingTheory.Completion.LocalRing
public import ReasLib.RingTheory.LocalRing.Cotangent.Surjective

/-!
# Formal arcs

A formal arc through a closed point is a morphism from the spectrum of a
complete discrete valuation ring which induces an isomorphism on residue fields.
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology

universe u

namespace AlgebraicGeometry.Scheme

/-- A formal arc through `p` with source the spectrum of the complete discrete valuation ring `R`. -/
structure FormalArc (X : Scheme.{u}) (p : closedPoints X) (R : Type u)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsCompleteLocalRing R] where
  /-- The morphism from the spectrum of the parameter ring. -/
  hom : Spec (.of R) ⟶ X
  /-- The closed point of the parameter spectrum maps to the marked point. -/
  hom_closedPoint : hom (IsLocalRing.closedPoint R) = p.1
  /-- The arc induces an isomorphism of residue fields. -/
  residueFieldMap_bijective :
    Function.Bijective (hom.residueFieldMap (IsLocalRing.closedPoint R))

namespace FormalArc

/-- The local ring homomorphism on stalks induced by a formal arc. -/
noncomputable def stalkMap {X : Scheme.{u}} {p : closedPoints X} {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsCompleteLocalRing R]
    (A : FormalArc X p R) : X.presheaf.stalk p.1 →+* R :=
  ((X.presheaf.stalkCongr (.of_eq A.hom_closedPoint.symm)).hom ≫
    (Scheme.stalkClosedPointTo A.hom :
      X.presheaf.stalk (A.hom (IsLocalRing.closedPoint R)) ⟶ CommRingCat.of R)).hom

end FormalArc

end AlgebraicGeometry.Scheme
