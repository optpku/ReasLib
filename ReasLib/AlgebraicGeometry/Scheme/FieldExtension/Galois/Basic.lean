/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Galois.Notation
public import Mathlib.CategoryTheory.Endomorphism
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Equivariance

/-!
# Galois automorphisms of field-extension base changes

This leaf specializes the equivariance API to `Gal(K / k)`.  The induced
scheme automorphism is exposed separately from any action on a chosen
topological invariant.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry

namespace FieldExtension.Galois

/-- The automorphism of `Spec K` induced by a `k`-automorphism of `K`. -/
noncomputable abbrev baseAut
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    (σ : Gal(K/k)) :
    Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom)

/-- A Galois automorphism of `Spec K` lies over `Spec k`. -/
theorem baseAut_over
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    (σ : Gal(K/k)) :
    baseAut k K σ ≫ FieldExtension.specMap k K =
      FieldExtension.specMap k K := by
  dsimp [baseAut, FieldExtension.specMap, Scheme.AffineBaseChange.specMap]
  rw [← Spec.map_comp]
  congr 1
  ext x
  exact σ.commutes x

/-- The endomorphism of a field-extension base change induced by a Galois element. -/
noncomputable abbrev map
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) (σ : Gal(K/k)) :
    FieldExtension.baseChange k K f ⟶ FieldExtension.baseChange k K f :=
  FieldExtension.Equivariance.map f (baseAut k K σ) (baseAut_over k K σ)

end FieldExtension.Galois

end AlgebraicGeometry
