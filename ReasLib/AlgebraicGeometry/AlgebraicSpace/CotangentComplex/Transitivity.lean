/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Embedding.Basic
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.CommSq
public import Mathlib.CategoryTheory.Sites.Adjunction
public import ReasLib.CategoryTheory.Sites.AlgebraicSheaf.FreeAlgebra
public import ReasLib.Algebra.Category.CommRing.Sheaf.Internal
public import ReasLib.Algebra.Category.CommRingCat.ULift
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Restriction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Differentials.BaseChange
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Differentials.Conormal
public import ReasLib.CategoryTheory.Adjunction.Iteration
public import ReasLib.AlgebraicTopology.SimplicialObject.Augmented.Composition.Pointwise
public import ReasLib.AlgebraicTopology.SimplicialObject.Augmented.Composition.Whiskering
public import ReasLib.CategoryTheory.Endofunctor.ComonadResolution.Construction
public import ReasLib.CategoryTheory.Endofunctor.Iteration.Natural
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import Mathlib.RingTheory.FreeRing
public import Mathlib.CategoryTheory.Sites.Point.Map
public import ReasLib.Algebra.Category.Ring.Sheaf.LocalHom
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Pullback
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesAtlasCharts
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.BaseChange
public import ReasLib.CategoryTheory.Sites.LocallyBijective.Inverse
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf.CommRing
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CotangentComplex
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import ReasLib.CategoryTheory.Sites.Sheafification.Abelian
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.PullbackMixedUniverse
public import Mathlib.Algebra.Category.Ring.FilteredColimits

/-!
# Transitivity of cotangent complexes of algebraic spaces

For composable morphisms `W ⟶ X ⟶ B` of algebraic spaces over a scheme `S`, this module
owns the cochain and derived cotangent complexes `L_{X/B}`, `Lp^* L_{X/B}`, and `L_{W/X}`,
together with the first two maps of the transitivity triangle in `D(O_W)`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor
open CategoryTheory.Limits
open CategoryTheory.Pretriangulated
open CategoryTheory.Sheaf
open CategoryTheory.Sheaf.InternalCommRing
open CategoryTheory.Sheaf.InternalRing
open CochainComplex
open HomologicalComplex
open ComplexShape
open Opposite
open AlgebraicTopology
open AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.CotangentComplex
open scoped Simplicial ZeroObject CategoryTheory.IteratedEndofunctor
open CategoryTheory.Sheaf.FreeAlgebra

-- Public constructions retain private component maps and proof laws.
set_option backward.privateInPublic true

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Cotangent

variable {S : Scheme.{u}}

/-- Weak sheafification of lifted commutative ring sheaves on the small étale site. -/
instance hasWeakSheafify_commRing_succ (X : AlgebraicSpace S) :
    HasWeakSheafify (smallEtaleTopology X) CommRingCat.{u + 1} := by
  let hcolim : ∀ U : smallEtaleSite X,
      PreservesColimitsOfShape ((smallEtaleTopology X).Cover U)ᵒᵖ
        (CategoryTheory.forget CommRingCat.{u + 1}) := fun U ↦
    @PreservesFilteredColimitsOfSize.preserves_filtered_colimits _ _ _ _
      (CategoryTheory.forget CommRingCat.{u + 1}) inferInstance _ _
      (@isFiltered_op_of_isCofiltered _ _
        (isCofiltered_of_semilatticeInf_nonempty ((smallEtaleTopology X).Cover U)))
  exact (@plusPlusAdjunction _ _ (smallEtaleTopology X) CommRingCat.{u + 1}
    _ _ _ _ _ _ _ _ hcolim _).isRightAdjoint

/-- Binary coproducts of lifted commutative ring sheaves on the small étale site. -/
instance (priority := high) sheafCommRing_succ_hasBinaryCoproducts (X : AlgebraicSpace S) :
    HasColimitsOfShape (Discrete WalkingPair)
      (Sheaf (smallEtaleTopology X) CommRingCat.{u + 1}) :=
  @Sheaf.instHasColimitsOfShape _ _ (smallEtaleTopology X) CommRingCat.{u + 1} _
    (Discrete WalkingPair) _ (hasWeakSheafify_commRing_succ X) inferInstance

/-- The underlying ring sheaf of a lifted commutative-ring sheaf. -/
abbrev ringOf {X : AlgebraicSpace S}
    (𝒪 : Sheaf (smallEtaleTopology X) CommRingCat.{u + 1}) :
    Sheaf (smallEtaleTopology X) RingCat.{u + 1} :=
  (sheafCompose (smallEtaleTopology X)
      (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj 𝒪

/-- The underlying ring-sheaf morphism of a morphism of lifted commutative-ring sheaves. -/
abbrev ringOfMap {X : AlgebraicSpace S}
    {𝒪 𝒪' : Sheaf (smallEtaleTopology X) CommRingCat.{u + 1}} (α : 𝒪 ⟶ 𝒪') :
    ringOf 𝒪 ⟶ ringOf 𝒪' :=
  (sheafCompose (smallEtaleTopology X)
      (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map α

/-- The free-forgetful adjunction for lifted commutative algebra sheaves. -/
def freeForgetAdjunction {X : AlgebraicSpace S}
    (A : Sheaf (smallEtaleTopology X) CommRingCat.{u + 1}) :
    Sheaf.composeAndSheafify (smallEtaleTopology X) CommRingCat.free ⋙ Under.costar A ⊣
      Under.forget A ⋙
        sheafCompose (smallEtaleTopology X) (CategoryTheory.forget CommRingCat.{u + 1}) :=
  (Sheaf.adjunction (smallEtaleTopology X) CommRingCat.adj).comp (Under.costarAdjForget A)

/-- The free-forgetful comonad endofunctor on lifted algebras under a fixed base sheaf. -/
def freeForgetEndo {X : AlgebraicSpace S}
    (A : Sheaf (smallEtaleTopology X) CommRingCat.{u + 1}) :
    Under A ⥤ Under A :=
  Under.forget A ⋙
    sheafCompose (smallEtaleTopology X) (CategoryTheory.forget CommRingCat.{u + 1}) ⋙
      Sheaf.composeAndSheafify (smallEtaleTopology X) CommRingCat.free ⋙
        Under.costar A

/-- The degree-`n` algebra of the standard resolution of `B` over `A`. -/
abbrev standardTerm {X : AlgebraicSpace S}
    (A : Sheaf (smallEtaleTopology X) CommRingCat.{u + 1}) (B : Under A)
    (n : SimplexCategoryᵒᵖ) : Under A :=
  (Endofunctor.iterate (freeForgetEndo A) (n.unop.len + 1)).obj B

/-- The augmentation from a standard-resolution term to the resolved algebra sheaf. -/
abbrev standardAugmentation {X : AlgebraicSpace S}
    (A : Sheaf (smallEtaleTopology X) CommRingCat.{u + 1}) (B : Under A)
    (n : SimplexCategoryᵒᵖ) :
    (standardTerm A B n).right ⟶ B.right :=
  (Endofunctor.iterate.fold (freeForgetEndo A)
      ((freeForgetAdjunction A).counit.app B) (n.unop.len + 1)).right

/-- The morphism of standard-resolution terms induced by a simplex operator. -/
def standardMap {X : AlgebraicSpace S}
    (A : Sheaf (smallEtaleTopology X) CommRingCat.{u + 1}) (B : Under A)
    {n m : SimplexCategoryᵒᵖ} (s : n ⟶ m) :
    standardTerm A B n ⟶ standardTerm A B m :=
  (EndofunctorResolution.simplicial.map (freeForgetAdjunction A).counit
      (freeForgetAdjunction A).toComonad.δ s).app B

/-- Restriction of lifted module sheaves along a morphism of lifted ring sheaves. -/
abbrev restrictAlong {X : AlgebraicSpace S}
    {O₀ O₁ : Sheaf (smallEtaleTopology X) CommRingCat.{u + 1}} (α : O₀ ⟶ O₁) :
    SheafOfModules.{u + 1} (ringOf O₁) ⥤ SheafOfModules.{u + 1} (ringOf O₀) :=
  SheafOfModules.restrictScalars (ringOfMap α)

/-- The morphism of standard-resolution terms induced by a morphism of algebras over a fixed
base. -/
def standardTermMap {X : AlgebraicSpace S}
    {A : Sheaf (smallEtaleTopology X) CommRingCat.{u + 1}} {B C : Under A}
    (h : B ⟶ C) (n : SimplexCategoryᵒᵖ) :
    standardTerm A B n ⟶ standardTerm A C n :=
  (Endofunctor.iterate (freeForgetEndo A) (n.unop.len + 1)).map h

/-- The square of structure maps used by the first transitivity map in a fixed degree. -/
theorem tensorTerm_w {X : AlgebraicSpace S}
    {A : Sheaf (smallEtaleTopology X) CommRingCat.{u + 1}} {B C : Under A}
    (h : B ⟶ C) (n : SimplexCategoryᵒᵖ) :
    (standardTerm A B n).hom ≫ (standardTermMap h n).right =
      (standardTerm A C n).hom :=
  (standardTermMap h n).w

/-- The iterated ring-sheaf map of standard-resolution terms induced by a map of bases and
resolved algebras. -/
def iterateRightHom {X : AlgebraicSpace S}
    {A A' : Sheaf (smallEtaleTopology X) CommRingCat.{u + 1}}
    {B : Under A} {B' : Under A'} (α : A ⟶ A') (β : B.right ⟶ B'.right)
    (n : ℕ) :
    ((Endofunctor.iterate (freeForgetEndo A) n).obj B).right ⟶
      ((Endofunctor.iterate (freeForgetEndo A') n).obj B').right :=
  match n with
  | 0 => β
  | n + 1 =>
      coprod.map α
        ((Sheaf.composeAndSheafify (smallEtaleTopology X) CommRingCat.free).map
          ((sheafCompose (smallEtaleTopology X)
              (CategoryTheory.forget CommRingCat.{u + 1})).map
            (iterateRightHom α β n)))

/-- The ring-sheaf map of standard-resolution terms induced by a map of bases and resolved
algebras. -/
irreducible_def standardTermRightHom {X : AlgebraicSpace S}
    {A A' : Sheaf (smallEtaleTopology X) CommRingCat.{u + 1}}
    {B : Under A} {B' : Under A'} (α : A ⟶ A') (β : B.right ⟶ B'.right)
    (n : SimplexCategoryᵒᵖ) :
    (standardTerm A B n).right ⟶ (standardTerm A' B' n).right :=
  iterateRightHom α β (n.unop.len + 1)

end AlgebraicGeometry.AlgebraicSpace.Cotangent
