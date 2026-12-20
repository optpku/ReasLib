/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Kaehler.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.Stalk
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.TangentSpace.Basic

/-!
# Cotangent spaces of scheme-theoretic fibres

This file compares the cotangent space of the distinguished point of a
scheme-theoretic fibre with the fibre of the relative Kähler differentials.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The conormal map from the cotangent space of the distinguished fibre
stalk to the Kähler differentials over the residue field of the image point. -/
noncomputable def fiberCotangentToKaehlerLinearMap
    {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :
    let A := fiberStalkAt f x
    let κ := fiberResidueFieldAt f x
    IsLocalRing.CotangentSpace A →ₗ[A] κ ⊗[A] Ω[A⁄S.residueField (f x)] :=
  let A := fiberStalkAt f x
  let κ := fiberResidueFieldAt f x
  let eCot : IsLocalRing.CotangentSpace A ≃ₗ[A]
      (RingHom.ker (algebraMap A κ)).Cotangent :=
    Ideal.Cotangent.equivOfEq _ _ IsLocalRing.ker_residue.symm
  (KaehlerDifferential.kerCotangentToTensor
    (S.residueField (f x)) A κ).comp eCot.toLinearMap

namespace FiberCotangent

end FiberCotangent

end AlgebraicGeometry.Scheme.Hom
