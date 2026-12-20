/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Extension.ExtendScalars
public import ReasLib.RingTheory.Kaehler.BaseChange

/-!
# Extended Conormal Sequences

Surjections onto a common algebra give canonical linear maps from first
cotangent homology to kernel cotangents and from kernel cotangents to tensor
products of Kähler differentials. These maps form exact sequences and are
natural in compatible algebra towers.
-/

@[expose] public section

open Algebra Algebra.Extension KaehlerDifferential
open scoped TensorProduct

universe u v w x

noncomputable section

namespace Algebra.H1Cotangent

/-- The canonical map from first cotangent homology to the cotangent module
of a surjective algebra map in a compatible tower. -/
def toKerCotangent (Λ : Type u) (A : Type v) (k : Type w)
    [CommRing Λ] [CommRing A] [CommRing k]
    [Algebra Λ A] [Algebra Λ k] [Algebra A k] [IsScalarTower Λ A k]
    (h : Function.Surjective (algebraMap A k)) :
    H1Cotangent Λ k →ₗ[k] (Extension.ofSurjective (Algebra.ofId A k) h).Cotangent :=
  by
    let h' : Function.Surjective (Algebra.ofId A k) := by
      intro y
      rcases h y with ⟨x, hx⟩
      exact ⟨x, hx⟩
    change H1Cotangent Λ k →ₗ[k] (Extension.ofSurjective (Algebra.ofId A k) h').Cotangent
    exact (Extension.ofSurjective (Algebra.ofId A k) h').h1CotangentEquivCotangent.toLinearMap.comp
      (map Λ A k k)

/-- The map on kernel cotangents induced by an algebra map between
compatible surjections onto a common algebra. -/
def kerCotangentMap (B : Type u) (A : Type v) (k : Type w)
    [CommRing B] [CommRing A] [CommRing k]
    [Algebra B A] [Algebra A k] [Algebra B k] [IsScalarTower B A k]
    (hB : Function.Surjective (algebraMap B k))
    (hA : Function.Surjective (algebraMap A k)) :
    (Extension.ofSurjective (Algebra.ofId B k) hB).Cotangent →ₗ[k]
      (Extension.ofSurjective (Algebra.ofId A k) hA).Cotangent :=
  by
    let hB' : Function.Surjective (Algebra.ofId B k) := by
      intro y
      rcases hB y with ⟨x, hx⟩
      exact ⟨x, hx⟩
    let hA' : Function.Surjective (Algebra.ofId A k) := by
      intro y
      rcases hA y with ⟨x, hx⟩
      exact ⟨x, hx⟩
    change (Extension.ofSurjective (Algebra.ofId B k) hB').Cotangent →ₗ[k]
      (Extension.ofSurjective (Algebra.ofId A k) hA').Cotangent
    exact Cotangent.map
      (R := B) (S := k) (R' := A) (S' := k)
      (P := Extension.ofSurjective (Algebra.ofId B k) hB')
      (P' := Extension.ofSurjective (Algebra.ofId A k) hA')
      { toRingHom := by
          change B →+* A
          exact algebraMap B A
        toRingHom_algebraMap := by
          intro element
          change algebraMap B A (algebraMap B B element) =
            algebraMap A A (algebraMap B A element)
          simp
        algebraMap_toRingHom := by
          intro element
          change algebraMap A k (algebraMap B A element) = algebraMap B k element
          exact (IsScalarTower.algebraMap_apply B A k element).symm }

end Algebra.H1Cotangent

namespace KaehlerDifferential

/-- The conormal map of a surjection, linear over its target algebra,
obtained from the kernel-cotangent differential by extending scalars. -/
def kerCotangentToTensor_extend (Λ : Type u) (A : Type v) (k : Type w)
    [CommRing Λ] [CommRing A] [CommRing k]
    [Algebra Λ A] [Algebra A k]
    (h : Function.Surjective (algebraMap A k)) :
    (Extension.ofSurjective (Algebra.ofId A k) h).Cotangent →ₗ[k] k ⊗[A] Ω[A⁄Λ] :=
  by
    let h' : Function.Surjective (Algebra.ofId A k) := by
      intro y
      rcases h y with ⟨x, hx⟩
      exact ⟨x, hx⟩
    let P := Extension.ofSurjective (Algebra.ofId A k) h'
    change P.Cotangent →ₗ[k] k ⊗[A] Ω[A⁄Λ]
    let l : P.Cotangent →ₗ[A] k ⊗[A] Ω[A⁄Λ] :=
      kerCotangentToTensor Λ A k ∘ₗ P.cotangentEquivCotangentKer.toLinearMap
    exact LinearMap.extendScalarsOfSurjective h' l

namespace ExtendedConormal

/-- For a surjective algebra map in a compatible tower, the base-change map
from the tensor product of Kähler differentials to the differentials of the
target algebra is surjective. -/
theorem mapBaseChange_surjective
    (Λ : Type u) [CommRing Λ] (A : Type v) (k : Type w)
    [CommRing A] [CommRing k]
    [Algebra Λ A] [Algebra A k] [Algebra Λ k] [IsScalarTower Λ A k]
    (h : Function.Surjective (algebraMap A k)) :
    Function.Surjective (mapBaseChange Λ A k) :=
  KaehlerDifferential.mapBaseChange_surjective Λ A k h

end ExtendedConormal

end KaehlerDifferential
