/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Basic
public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.ResidueChange
public import ReasLib.CategoryTheory.Fibered.CategoricalPullback.Fiber.Reverse
public import ReasLib.CategoryTheory.Fibered.Cleavage.Basic.Intrinsic
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Map.Basic
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Map.CospanTransform
public import ReasLib.AlgebraicGeometry.Scheme.Artinian.Local
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Coherence
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import ReasLib.AlgebraicGeometry.FormalDeformation.Predeformation.Scheme
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.OneCell
public import ReasLib.CategoryTheory.Cofibered.InGroupoids
public import ReasLib.AlgebraicGeometry.FormalDeformation.Predeformation.ResidueExtension

/-!
# Change-of-field comparison of predeformation categories

A finite residue-field extension `k → l` induces a canonical 1-morphism of categories
cofibered in groupoids from the residue-field reindexing `(ℱ_{𝒳, k, x₀})_{l/k}` to
`ℱ_{𝒳, l, x_{l,0}}`. Under condition (RS) this 1-morphism is an equivalence.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor Limits
open ArtinianLocalAlgCat
open scoped BasedFunctor CategoricalPullback

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver.Predeformation

variable {S : Scheme.{u}} [IsLocallyNoetherian S]
variable {Λ : Type u} [CommRing Λ] [IsNoetherianRing Λ]
variable (k l : Type u) [Field k] [Algebra Λ k] [Module.Finite Λ k]
  [Field l] [Algebra Λ l] [Module.Finite Λ l]
  [Algebra k l] [IsScalarTower Λ k l] [Module.Finite k l]
variable (openImmersion : Spec (CommRingCat.of Λ) ⟶ S) [IsOpenImmersion openImmersion]
variable (kToS : Spec (CommRingCat.of k) ⟶ S) [LocallyOfFiniteType kToS]
variable (h_factor : Spec.map (CommRingCat.ofHom (algebraMap Λ k)) ≫ openImmersion = kToS)
variable (X : GroupoidsOver S) (x0 : X.p.Fiber (Over.mk kToS))

-- Permit this private implementation adapter in the two public construction bodies below.
set_option backward.privateInPublic true in
/-- Factor an ambient arrow of `𝒳` through the selected cartesian lift of a morphism of `Over S`. -/
private def factorOver {U V W : Over S} (f : V ⟶ U) (g : W ⟶ V) (x : X.p.Fiber U) {y}
    (φ : y ⟶ x.1) (hφ : X.p.IsHomLift (g ≫ f) φ) : y ⟶ (Chosen.reindexObj X.p f x).1 :=
  @Chosen.cartesianFactor _ _ _ _ X.p _ U V W f g x y φ hφ

-- The concrete object construction uses the private explicit-proof adapter only internally.

-- The concrete arrow construction uses the same private adapter without exposing its binders.

end AlgebraicGeometry.GroupoidsOver.Predeformation
