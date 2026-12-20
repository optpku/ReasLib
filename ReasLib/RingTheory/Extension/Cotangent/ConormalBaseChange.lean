/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Defs
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.LinearAlgebra.TensorProduct.BaseRing

/-!
# Conormal cokernels after base change

This file packages the conormal sequence attached to a surjective presentation
`B → A` and a map `A → L`.  The quotient `B / ker(B → A)` is retained as
the scalar owner of `ker(B → A) / ker(B → A) ^ 2`; its canonical equivalence
with `A` keeps the public construction independent of temporary algebra
instances.
-/

@[expose] public section

noncomputable section

open Ideal IsLocalRing
open scoped TensorProduct

universe u v w x

namespace AlgHom

/-- A surjective presentation `B → A` of the source of an algebra map
`φ : A →ₐ[R] L`.  The map to `L` is derived as `φ.comp toA`. -/
@[stacks 0BJ5]
structure SurjectivePresentation
    {R : Type u} {A : Type v} {L : Type w}
    [CommRing R] [CommRing A] [CommRing L] [Algebra R A] [Algebra R L]
    (φ : A →ₐ[R] L) where
  /-- The presenting algebra. -/
  B : Type x
  /-- The commutative-ring structure on the presenting algebra. -/
  instCommRingB : CommRing B
  /-- The `R`-algebra structure on the presenting algebra. -/
  instAlgebraRB : Algebra R B
  /-- The surjective presentation map. -/
  toA : B →ₐ[R] A
  /-- The presentation map is surjective. -/
  surjective : Function.Surjective toA

attribute [instance] SurjectivePresentation.instCommRingB
attribute [instance] SurjectivePresentation.instAlgebraRB

namespace SurjectivePresentation

variable {R : Type u} {A : Type v} {L : Type w}
variable [CommRing R] [CommRing A] [CommRing L] [Algebra R A] [Algebra R L]
variable {φ : A →ₐ[R] L} (P : φ.SurjectivePresentation)

/-- Bundle an explicit surjective `R`-algebra map as a surjective presentation. -/
def of {B : Type x} [CommRing B] [Algebra R B]
    (f : B →ₐ[R] A) (hf : Function.Surjective f) : φ.SurjectivePresentation where
  B := B
  instCommRingB := inferInstance
  instAlgebraRB := inferInstance
  toA := f
  surjective := hf

/-- The composite map from the presenting algebra to the target. -/
def toTarget : P.B →ₐ[R] L :=
  φ.comp P.toA

/-- The target carries the algebra structure induced by the composite presentation map. -/
noncomputable instance : Algebra P.B L :=
  P.toTarget.toAlgebra

/-- The kernel ideal of the surjective presentation. -/
abbrev kernel : Ideal P.B :=
  RingHom.ker P.toA.toRingHom

/-- The quotient of the presenting algebra by the kernel of the presentation. -/
abbrev quotient :=
  P.B ⧸ P.kernel

/-- The first-isomorphism equivalence `B / ker(B → A) ≃ₐ[R] A`. -/
@[stacks 0BJ5]
noncomputable def quotientEquiv : P.quotient ≃ₐ[R] A :=
  Ideal.quotientKerAlgEquivOfSurjective P.surjective

/-- The presented algebra carries the algebra structure induced by the first-isomorphism
equivalence. -/
noncomputable instance : Algebra P.quotient A :=
  P.quotientEquiv.toAlgHom.toAlgebra

/-- The quotient presentation and target are related by the canonical composite through `A`. -/
noncomputable instance : Algebra P.quotient L :=
  (φ.comp P.quotientEquiv.toAlgHom).toAlgebra

/-- The closed-center ideal on the presenting algebra, obtained by contracting the maximal ideal
of a local target. -/
def closedCenter [IsLocalRing L] : Ideal P.B :=
  Ideal.comap P.toTarget.toRingHom (maximalIdeal L)

/-- The target module `L ⊗[ B ] Ω[B/R]` of the base-changed conormal map. -/
abbrev ConormalTarget :=
  L ⊗[P.B] Ω[P.B⁄R]

/-- The source `(L ⊗[ B / ker(B → A) ] ker(B → A) / ker(B → A) ^ 2)` of the
base-changed conormal map. -/
abbrev ConormalSource :=
  L ⊗[P.quotient] P.kernel.Cotangent

/-- Scalar multiplication contracts `L ⊗[ B / ker(B → A) ] (L ⊗[ B ] Ω[B/R])`
to `L ⊗[ B ] Ω[B/R]`. -/
noncomputable def targetTensorAction :
    L ⊗[P.quotient] P.ConormalTarget →ₗ[L] P.ConormalTarget :=
  TensorProduct.AlgebraTensorModule.lift <|
    LinearMap.restrictScalarsₗ P.quotient L P.ConormalTarget P.ConormalTarget L ∘ₗ
      LinearMap.lsmul L P.ConormalTarget

end SurjectivePresentation

end AlgHom
