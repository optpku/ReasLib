/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.FiberedCategory.HomLift
public import Mathlib.CategoryTheory.Functor.OfSequence
public import ReasLib.CategoryTheory.InverseSystem.Sequential
public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import ReasLib.CategoryTheory.Fibered.Groupoids.Bicategory
public import ReasLib.AlgebraicGeometry.FormalDeformation.Predeformation.Scheme
public import ReasLib.AlgebraicGeometry.FormalSpace.AdicDiagram
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic

/-!
# Adic systems as formal objects of a residue-point predeformation category

A forward system over the maximal-adic quotient spectra gives an inverse system
of residue lifts over the canonical Artinian truncations.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry IsLocalRing Functor

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver.Predeformation

variable {S : Scheme.{u}} [IsLocallyNoetherian S]
variable {X : GroupoidsOver S}
variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsCompleteLocalRing R]
variable (toS : Spec (CommRingCat.of R) ⟶ S)

/-- The residue-field point induced by a structure morphism from a local ring spectrum. -/
def adicResidueToS : Spec (CommRingCat.of (ResidueField R)) ⟶ S :=
  Spec.map (CommRingCat.ofHom (residue R)) ≫ toS

variable (objects : ℕ → X.total) (step : ∀ n, objects n ⟶ objects (n + 1))
variable (over_obj : ∀ n, X.p.obj (objects n) =
  AdicPresentation.stage toS (maximalIdeal R) n)
variable (over_step : ∀ n, X.p.IsHomLift
  ((AdicPresentation.diagram toS (maximalIdeal R)).map (homOfLE (Nat.le_succ n))) (step n))

/-- The composite of the supplied forward transitions from stage zero to stage `n`. -/
def adicFromResidue (n : ℕ) : objects 0 ⟶ objects n :=
  (Functor.ofSequence step).map (homOfLE (Nat.zero_le n))

variable {Λ : Type u} [CommRing Λ] [IsNoetherianRing Λ]
variable [Algebra Λ R] [Module.Finite Λ (ResidueField R)]
variable (openImmersion : Spec (CommRingCat.of Λ) ⟶ S) [IsOpenImmersion openImmersion]
variable (h_toS : Spec.map (CommRingCat.ofHom (algebraMap Λ R)) ≫ openImmersion = toS)

variable [LocallyOfFiniteType (adicResidueToS toS)]

end AlgebraicGeometry.GroupoidsOver.Predeformation
