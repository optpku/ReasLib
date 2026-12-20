/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Module.RingHom
public import Mathlib.Algebra.Ring.Opposite
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import ReasLib.RingTheory.RingHom.SquareZero

/-!
# Square-zero thickenings over a fixed commutative ring

A morphism of square-zero extensions of a fixed commutative ring `A` is a ring
map over `A`. The kernels of the structure maps are canonically `A`-modules,
and a short exact sequence of such morphisms is exactness of `0 → I3 → I2 → I1 → 0`.
In that case the first thickening is canonically the trivial square-zero
extension `TrivSqZeroExt A I1`.
-/

@[expose] public section

open CategoryTheory TrivSqZeroExt

noncomputable section

universe u

namespace AlgebraicGeometry.Deformation

variable {A A' B' C' A1' A2' A3' : Type u}
variable [CommRing A] [CommRing A'] [CommRing B'] [CommRing C']
variable [CommRing A1'] [CommRing A2'] [CommRing A3']

/-- Opposite scalars on an `A`-module, using that `A` is commutative. -/
instance (priority := 100) instModuleOp {M : Type u} [AddCommGroup M] [Module A M] :
    Module Aᵐᵒᵖ M :=
  Module.compHom M ((RingHom.id A).fromOpposite mul_comm)

/-- Scalar actions of `A` and `Aᵐᵒᵖ` agree on an `A`-module. -/
instance (priority := 100) instIsCentralScalar {M : Type u} [AddCommGroup M] [Module A M] :
    IsCentralScalar A M where
  op_smul_eq_smul _ _ := rfl

/-- A morphism of square-zero extensions of a fixed commutative ring `A`. -/
abbrev Hom (π : A' →+* A) (σ : B' →+* A) [π.IsSquareZeroExtension]
    [σ.IsSquareZeroExtension] := {f : A' →+* B' // σ.comp f = π}

/-- The underlying ring homomorphism of a morphism of square-zero extensions. -/
def Hom.hom {π : A' →+* A} {σ : B' →+* A} [π.IsSquareZeroExtension]
    [σ.IsSquareZeroExtension] (f : Hom π σ) : A' →+* B' := f.1

/-- The commuting condition of a morphism of square-zero extensions. -/
theorem Hom.comm {π : A' →+* A} {σ : B' →+* A} [π.IsSquareZeroExtension]
    [σ.IsSquareZeroExtension] (f : Hom π σ) : σ.comp f.hom = π := f.2

/-- Package a ring homomorphism over `A` as a morphism of square-zero
extensions. -/
def Hom.of {π : A' →+* A} {σ : B' →+* A} [π.IsSquareZeroExtension]
    [σ.IsSquareZeroExtension] (f : A' →+* B') (hf : σ.comp f = π) : Hom π σ where
  val := f
  property := hf

/-- The identity morphism of a square-zero extension of `A`. -/
def Hom.id (π : A' →+* A) [π.IsSquareZeroExtension] : Hom π π where
  val := RingHom.id A'
  property := RingHom.comp_id π

/-- The underlying ring homomorphism of `Hom.of` is the given map. -/
theorem Hom.of_hom {π : A' →+* A} {σ : B' →+* A} [π.IsSquareZeroExtension]
    [σ.IsSquareZeroExtension] (f : A' →+* B') (hf : σ.comp f = π) :
    (Hom.of f hf).hom = f := rfl

/-- The identity morphism has underlying identity ring homomorphism. -/
theorem Hom.id_hom (π : A' →+* A) [π.IsSquareZeroExtension] :
    (Hom.id π).hom = RingHom.id A' := rfl

/-- A morphism of square-zero extensions lies over `A`. -/
theorem Hom.spec {π : A' →+* A} {σ : B' →+* A} [π.IsSquareZeroExtension]
    [σ.IsSquareZeroExtension] (f : Hom π σ) : σ.comp f.hom = π := f.comm

/-- The kernel of a square-zero extension `π : A' →+* A`, viewed as the
`A`-module of infinitesimal thickenings. -/
abbrev kernelModule (π : A' →+* A) [π.IsSquareZeroExtension] : Type u :=
  RingHom.ker π

namespace IsShortExact

end IsShortExact

end AlgebraicGeometry.Deformation
