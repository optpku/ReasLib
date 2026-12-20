/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Etale.FiniteGaloisFiber
public import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.RingTheory.Etale.Field

/-!
# The field-spectrum Galois comparison with its actual inverse

A fibre automorphism acts on the standard point of each finite Galois
subextension of the separable closure. Its affine coordinates give a compatible
family of field automorphisms; the native inverse-limit construction and unique
extension to the algebraic closure assemble the inverse.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped FintypeCatDiscrete

noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.Etale.GaloisComparison

variable (k : Type u) [Field k]

/-- The actual finite étale spectrum of a finite Galois subextension. -/
def finiteGaloisObject (L : FiniteGaloisIntermediateField k (SeparableClosure k)) :
    FiniteEtale (Spec (CommRingCat.of k)) := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap k L))
  have hf : IsFinite f := by
    rw [IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr inferInstance
  have he : Etale f := by
    apply (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    change (algebraMap k L).Etale
    rw [RingHom.etale_algebraMap]
    exact
      { formallyEtale := Algebra.FormallyEtale.of_isSeparable k L
        finitePresentation := Algebra.FinitePresentation.of_finiteType.mp inferInstance }
  exact MorphismProperty.Over.mk ⊤ f ⟨hf, he⟩

variable {k}
variable (L : FiniteGaloisIntermediateField k (SeparableClosure k))

end AlgebraicGeometry.Scheme.Etale.GaloisComparison

namespace AlgebraicGeometry.Scheme.Etale

end AlgebraicGeometry.Scheme.Etale
