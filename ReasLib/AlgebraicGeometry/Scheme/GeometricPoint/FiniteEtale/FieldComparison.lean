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
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# Finite field-fibre comparison for a prescribed closure embedding

Finite affine coordinates are evaluated in the given source field and descended
through the relative algebraic closure. The inverse uses the supplied embedding;
it does not select a preimage from an admitted finite-fibre bijection.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.GeometricPoint.FieldComparison

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
variable (ι : AlgebraicClosure k →ₐ[k] Ω)

/-- The prescribed closure embedding has algebraic values. -/
theorem embedding_mem (x : AlgebraicClosure k) :
    ι x ∈ algebraicClosure k Ω :=
  mem_algebraicClosure_iff'.mpr ((Algebra.IsIntegral.isIntegral x).map ι)

/-- Restrict the specified embedding to the relative algebraic closure. -/
def algebraicInclusion : AlgebraicClosure k →ₐ[k] algebraicClosure k Ω :=
  ι.codRestrict (algebraicClosure k Ω).toSubalgebra (embedding_mem ι)

/-- The prescribed embedding identifies the two algebraic closures by the native
algebraic Schroeder--Bernstein theorem. -/
def algebraicEquiv : AlgebraicClosure k ≃ₐ[k] algebraicClosure k Ω :=
  AlgEquiv.ofBijective (algebraicInclusion ι)
    (Algebra.IsAlgebraic.algHom_bijective₂ (algebraicInclusion ι)
      (IsAlgClosed.lift : algebraicClosure k Ω →ₐ[k] AlgebraicClosure k)).1

variable (Y : FiniteEtale (Spec (CommRingCat.of k)))

/-- Evaluate the actual finite affine coordinates at the supplied fibre point. -/
def pointEvaluation
    (y : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k Ω))) ⟶ Over.mk Y.hom) :
    Γ(Y.left, ⊤) →+* Ω :=
  (y.left.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom).hom

end AlgebraicGeometry.Scheme.GeometricPoint.FieldComparison
