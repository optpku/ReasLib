/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Exact.Basic
public import ReasLib.RingTheory.Extension.Presentation.LengthTwo.Terms
public import ReasLib.RingTheory.Ideal.Tensor.MultiplicationKernel

/-!
# Tensor kernels of length-two polynomial presentations

The exterior, conormal, and degeneracy summands give explicit tensor maps.
The difference of the two faces has a canonical module cokernel and a
right-exact conormal exterior comparison.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open Algebra Ideal MvPolynomial
open scoped TensorProduct

noncomputable section

universe u

namespace Algebra.Presentation.LengthTwo

variable {A B ι σ : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- The augmentation of the degree-one polynomial ring obtained from the zero face. -/
def term1AlgHom (P : Presentation A B ι σ) : term1 P →ₐ[A] B :=
  (aeval P.val).comp (faceZero P)

/-- The ideal of the degree-one augmentation. -/
def term1Ker (P : Presentation A B ι σ) : Ideal (term1 P) :=
  RingHom.ker (term1AlgHom P).toRingHom

/-- The degree-zero multiplication kernel as a module over the presented algebra. -/
def term0MulKerModuleCat (P : Presentation A B ι σ) : ModuleCat.{u} B :=
  (ModuleCat.restrictScalars P.quotientEquiv.symm.toRingHom).obj
    (mulKerQuotientModuleCat P.ker)

/-- The conormal module with scalars transported along the presentation quotient equivalence. -/
def kerCotangentModuleCat (P : Presentation A B ι σ) : ModuleCat.{u} B :=
  (ModuleCat.restrictScalars P.quotientEquiv.symm.toRingHom).obj
    (ModuleCat.of (P.Ring ⧸ P.ker) P.ker.Cotangent)

/-- A defining relation as an element of the presentation ideal. -/
def relationKer (P : Presentation A B ι σ) (t : σ) : P.ker :=
  ⟨P.relation t, P.relation_mem_ker t⟩

/-- The product of exterior, conormal, and degree-zero tensor-kernel factors. -/
def torTwoTerm1SourceModuleCat (P : Presentation A B ι σ) : ModuleCat.{u} B :=
  ModuleCat.of B ((⋀[B]^2 (σ →₀ B)) ×
    (σ →₀ kerCotangentModuleCat P) × term0MulKerModuleCat P)

end Algebra.Presentation.LengthTwo
