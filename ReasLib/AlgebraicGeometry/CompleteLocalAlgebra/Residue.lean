/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.CompleteLocalAlgebra.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Artinian.ResidueFactorization

/-!
# Residue-field points of complete local algebras

For a complete local algebra `A` over a scheme `S`, the residue homomorphism
induces `residueToSpec` from the spectrum of the residue field to `Spec A`.
Its composite with the structure morphism is locally of finite type over
`S`. The map `residueOverHom` packages the residue morphism in `Over S`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor IsLocalRing

noncomputable section

universe u

namespace AlgebraicGeometry.CompleteLocalSAlgebra

variable {S : Scheme.{u}}

/-- Canonical morphism `Spec(κ(A)) ⟶ Spec(A)` induced by the residue map. -/
def residueToSpec (A : CompleteLocalSAlgebra S) :
    Spec (CommRingCat.of (ResidueField A.carrier)) ⟶
      Spec (CommRingCat.of A.carrier) :=
  Spec.map (CommRingCat.ofHom (residue A.carrier))

/-- Structure morphism `Spec(κ(A)) ⟶ S` of the residue field of `A`. -/
def residueToS (A : CompleteLocalSAlgebra S) :
    Spec (CommRingCat.of (ResidueField A.carrier)) ⟶ S :=
  A.residueToSpec ≫ A.toS

/-- `residueToS` is the residue-field spectrum of `A` over `S`. -/
theorem residueToS_eq (A : CompleteLocalSAlgebra S) :
    A.residueToS =
      Spec.map (CommRingCat.ofHom (residue A.carrier)) ≫ A.toS := rfl

/-- The residue-field point of a complete local `S`-algebra remains locally of
finite type over `S`. -/
instance instLocallyOfFiniteType_residueToS (A : CompleteLocalSAlgebra S) :
    LocallyOfFiniteType A.residueToS :=
  A.residue_locallyOfFiniteType

/-- Residue morphism `Spec(κ(A)) ⟶ Spec(A)` in `Over S`. -/
def residueOverHom (A : CompleteLocalSAlgebra S) :
    Over.mk A.residueToS ⟶ Over.mk A.toS :=
  Over.homMk A.residueToSpec rfl

/-- The underlying scheme morphism of `residueOverHom` is `residueToSpec`. -/
theorem residueOverHom_left (A : CompleteLocalSAlgebra S) :
    (A.residueOverHom).left = A.residueToSpec := rfl

end AlgebraicGeometry.CompleteLocalSAlgebra
