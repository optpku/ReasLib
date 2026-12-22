/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.KTheory.Milnor.Norm
public import ReasLib.AlgebraicGeometry.Scheme.Excellent
public import ReasLib.Topology.Specialization.Dimension
public import ReasLib.RingTheory.KrullDimension.HeightOne
public import ReasLib.RingTheory.Localization.FractionRing.HeightOne.Unit
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.RingTheory.KrullDimension.Regular
import ReasLib.RingTheory.Ideal.AssociatedPrime.Regular
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import ReasLib.RingTheory.Ideal.AssociatedPrime.Module
import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Multiplicity

/-!
# Coniveau terms for Milnor K-theory

Given a specialization of scheme points, this file constructs the local domain obtained by
quotienting the stalk at the specialized point by the kernel of its map to the residue field
at the generalization. The quotient has a canonical algebra structure in that residue field.

For an integer-valued function on the points of a scheme, the coniveau term at level `j`
is the direct sum of the degree-`i` Milnor K-groups of the residue fields at points with
value `j`. The file also provides the inclusions of the individual summands.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry
open scoped BigOperators DirectSum
open Classical

universe u v w

namespace MilnorK.Coniveau

/-- The canonical map from the stalk at a specialization point to the residue field at its
generization. -/
def specializationToResidue {X : Scheme.{u}} {x y : X} (h : x ⤳ y) :
    X.presheaf.stalk y →+* X.residueField x :=
  (X.residue x).hom.comp (X.presheaf.stalkSpecializes h).hom

/-- The canonical local domain attached to a specialization `x ⤳ y`: the
stalk at `y`, modulo the kernel of its map to `κ(x)`. -/
abbrev SpecializationLocalRing {X : Scheme.{u}} {x y : X} (h : x ⤳ y) :=
  X.presheaf.stalk y ⧸ RingHom.ker (specializationToResidue h)

/-- The specialization quotient is an algebra in the residue field of the generization. -/
instance instAlgebraSpecializationLocalRing {X : Scheme.{u}} {x y : X} (h : x ⤳ y) :
    Algebra (SpecializationLocalRing h) (X.residueField x) :=
  (Ideal.Quotient.lift (RingHom.ker (specializationToResidue h))
    (specializationToResidue h) fun _ ha ↦ ha).toAlgebra

/-- The Milnor K-group direct sum over the points of dimension `j`. -/
abbrev Term (X : Scheme.{u}) (δ : X → ℤ) (i : ℕ) (j : ℤ) :=
  ⨁ x : {x : X // δ x = j}, Group i (X.residueField x.1)

/-- The canonical inclusion of one residue-field summand into a coniveau term. -/
noncomputable def termOf {X : Scheme.{u}} {δ : X → ℤ} {i : ℕ} {j : ℤ}
    (x : {x : X // δ x = j}) :
    Group i (X.residueField x.1) →+ Term X δ i j :=
  @DirectSum.of _ (fun y : {y : X // δ y = j} ↦ Group i (X.residueField y.1)) _
    (Classical.decEq _) x

end MilnorK.Coniveau
