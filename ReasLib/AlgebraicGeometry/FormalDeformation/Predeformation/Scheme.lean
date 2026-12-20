/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Opposites
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Residue

/-!
# Spectra of Artinian local algebras as objects of `Over S`

A chosen affine open `Spec(Λ) ⊂ S` sends an object `A` of `ArtinianLocalAlgCat Λ k`
to the factorization `Spec(A) ⟶ S` through that open, and sends a morphism of
Artinian local `Λ`-algebras to the reversed morphism in `Over S`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver.Predeformation

variable {S : Scheme.{u}} [IsLocallyNoetherian S]
variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable (openImmersion : Spec (CommRingCat.of Λ) ⟶ S) [IsOpenImmersion openImmersion]

/-- The object `Spec(A) ⟶ S` of `Over S` obtained by composing `Spec` of the structure
map `Λ → A` with the chosen affine open `Spec(Λ) ⟶ S`. -/
def specOver (A : ArtinianLocalAlgCat Λ k) : Over S :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap Λ A.carrier)) ≫ openImmersion)

variable (kToS : Spec (CommRingCat.of k) ⟶ S) [LocallyOfFiniteType kToS]

end AlgebraicGeometry.GroupoidsOver.Predeformation
