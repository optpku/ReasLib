/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint.Map
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Fiber
public import Mathlib.CategoryTheory.Limits.FintypeCat
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.FiberColimits
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.MonoComplement
public import ReasLib.CategoryTheory.Galois.SetValued
public import Mathlib.Data.Fintype.Shrink
public import ReasLib.CategoryTheory.Galois.Equivalence
public import ReasLib.Topology.Algebra.Category.ProfiniteGrp.HatZ
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.FieldTheory.Perfect

/-!
# Finite-field coordinates for geometric Frobenius degree

The reverse map to profinite integers evaluates the actual fiber automorphism
on finite-field covers and assembles the finite quotient coordinates.
-/

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open CategoryTheory.PreGaloisCategory
noncomputable section
open ProfiniteGrp (integerGroup hatZ)

namespace AlgebraicGeometry.Scheme.FiniteEtale.FiniteField

variable (p : ℕ) [Fact p.Prime]

/-- The prime-field algebra is obtained from the specified spectrum morphism. -/
abbrev pointAlgebra (s : GeometricPoint (Spec (.of (ZMod p)))) : Algebra (ZMod p) s.K :=
  (Spec.preimage s.hom).hom.toAlgebra

/-- A finite quotient of the actual lifted integer group. -/
abbrev IntegerQuotient (H : FiniteIndexNormalSubgroup integerGroup.{1}) :=
  integerGroup.{1} ⧸ H.toSubgroup

/-- Its finite cardinality specifies the degree of the testing finite field. -/
def quotientDegree (H : FiniteIndexNormalSubgroup integerGroup.{1}) : ℕ :=
  Nat.card (IntegerQuotient H)

/-- The finite splitting field of the polynomial of the specified quotient degree. -/
abbrev quotientField (H : FiniteIndexNormalSubgroup integerGroup.{1}) :=
  GaloisField p (quotientDegree H)

/-- The actual prime-field spectrum morphism. -/
def quotientFieldMap (H : FiniteIndexNormalSubgroup integerGroup.{1}) :
    Spec (.of (quotientField p H)) ⟶ Spec (.of (ZMod p)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (quotientField p H)))

/-- A native proved algebraic-embedding construction supplies a test fiber point. -/
def quotientEmbedding (s : GeometricPoint (Spec (.of (ZMod p))))
    (H : FiniteIndexNormalSubgroup integerGroup.{1}) :
    letI := pointAlgebra p s
    quotientField p H →ₐ[ZMod p] s.K := by
  letI := pointAlgebra p s
  letI : IsAlgClosed s.K := s.isAlgClosed
  exact IsAlgClosed.lift

/-- The class of the integer one generates each finite quotient. -/
def quotientGenerator (H : FiniteIndexNormalSubgroup integerGroup.{1}) : IntegerQuotient H :=
  QuotientGroup.mk (Multiplicative.ofAdd (ULift.up (1 : ℤ)))

end AlgebraicGeometry.Scheme.FiniteEtale.FiniteField
