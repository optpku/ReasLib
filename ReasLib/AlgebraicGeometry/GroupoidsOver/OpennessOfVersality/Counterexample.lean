/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ReasLib.AlgebraicGeometry.GroupoidsOver.OpennessOfVersality.Counterexample.Basic
public import ReasLib.CategoryTheory.Category.ULift
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.TwoCell
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.Equivalence
public import ReasLib.AlgebraicGeometry.GroupoidsOver.LimitPreservingOnObjects
public import ReasLib.AlgebraicGeometry.GroupoidsOver.FormalObject.Approximation
public import ReasLib.AlgebraicGeometry.GroupoidsOver.OpennessOfVersality
public import ReasLib.AlgebraicGeometry.Scheme.Artinian.Local
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Coherence
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.CatCommSqOver
public import ReasLib.AlgebraicGeometry.FormalDeformation.DualNumber
public import ReasLib.CategoryTheory.Functor.IsomorphismClasses
public import ReasLib.CategoryTheory.Cofibered.InGroupoids
public import ReasLib.CategoryTheory.Cofibered.Fiber
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.SquareZeroFunctor
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Pushforward
public import ReasLib.CategoryTheory.Fibered.InfinitesimalAutomorphisms
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.IndexedFunctor.StrongTrans.ToIndexed

/-!
# Failure of openness of versality for an annihilator covering condition

The covering subfibration satisfies the stack, limit, deformation, finiteness,
and approximation conditions, while its versal locus need not be open.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor
open AlgebraicGeometry.GroupoidsOver
open AlgebraicGeometry.GroupoidsOver.Predeformation
open Functor.Fiber
open scoped AlgebraicGeometry Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.ArtinVersalityCounterexample

variable (k : Type u) [Field k]

/-- The morphism `Spec(k') ⟶ Spec(Λ)` associated to a finite type `Λ`-field `k'`. -/
def fieldToBase (k' : Type u) [Field k'] [Algebra (coordRing k) k']
    [Module.Finite (coordRing k) k'] :
    Spec (CommRingCat.of k') ⟶ baseScheme k :=
  (specOver (𝟙 (baseScheme k)) (ArtinianLocalAlgCat.residue (coordRing k) k')).hom

/-- The identity chart `Spec(Λ) ⟶ Spec(Λ)` factors the residue morphism of `k'`. -/
theorem fieldToBase_factor (k' : Type u) [Field k'] [Algebra (coordRing k) k']
    [Module.Finite (coordRing k) k'] :
    Spec.map (CommRingCat.ofHom (algebraMap (coordRing k) k')) ≫ 𝟙 (baseScheme k) =
      fieldToBase k k' :=
  rfl

end AlgebraicGeometry.ArtinVersalityCounterexample
