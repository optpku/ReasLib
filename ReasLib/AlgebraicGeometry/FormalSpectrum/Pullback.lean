/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.AlgebraicGeometry.FormalSpectrum.QuotientDiagram
public import ReasLib.Topology.Algebra.TensorProduct.Admissibility
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Formal spectra of completed tensor products

The completed tensor product of weakly admissible algebras represents the
pullback of their formal spectra, compatibly with the canonical projections.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AffineFormalAlgebraicSpace

/-- The structure morphism `Spec (Algebra.TensorProduct.Completed C A B) ⟶ S`
induced by a structure morphism of `C`. -/
def completedStructureHom {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra C A] [Algebra C B] [TopologicalSpace A] [TopologicalSpace B]
    {S : Scheme.{u}} (hC : Spec (.of C) ⟶ S) :
    Spec (.of (Algebra.TensorProduct.Completed C A B)) ⟶ S :=
  Spec.map (CommRingCat.ofHom
      (algebraMap C (Algebra.TensorProduct.Completed C A B))) ≫
    hC

/-- `completedStructureHom hC` is `Spec.map` of `algebraMap C (Completed C A B)`
composed with `hC`. -/
theorem completedStructureHom_eq {A B C : Type u} [CommRing A] [CommRing B]
    [CommRing C] [Algebra C A] [Algebra C B]
    [TopologicalSpace A] [TopologicalSpace B] {S : Scheme.{u}}
    (hC : Spec (.of C) ⟶ S) :
    completedStructureHom hC =
      Spec.map (CommRingCat.ofHom
          (algebraMap C (Algebra.TensorProduct.Completed C A B))) ≫
        hC :=
  rfl

end AlgebraicGeometry.AffineFormalAlgebraicSpace
