/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Definition
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Bicategorical
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import ReasLib.CategoryTheory.Fibered.InheritedPrecoverage.Basic
public import ReasLib.CategoryTheory.Sites.Precoverage.Continuous
public import ReasLib.CategoryTheory.Sites.Precoverage.CoverLifting
public import ReasLib.CategoryTheory.Fibered.InheritedTopology
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
public import ReasLib.CategoryTheory.Sites.Topos.Continuous
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.OneCell
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Topology
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Cleavage
public import ReasLib.CategoryTheory.Fibered.Cleavage.ReindexIso.Choice.Basic
public import ReasLib.CategoryTheory.Fibered.Cleavage.ReindexIso.Coherence
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.OppositeLocallyDiscrete
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Coherence
public import ReasLib.CategoryTheory.Fibered.CategoryOver.HomPresheaf.Naturality
public import ReasLib.CategoryTheory.Sites.LocallyBijective.SheafLift
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.TwoCell
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.Equivalence
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.IndexedFunctor.StrongTrans.ToIndexed
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Precomposition
public import ReasLib.CategoryTheory.Sites.Sheafification.Map
public import ReasLib.CategoryTheory.Sites.SpecialCocontinuous
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Stackification.SmallCover
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Core
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.CategoryTheory.Sites.IsSheafFor

/-! # Compatible-section extension along local equivalences -/

@[expose] public section

set_option backward.privateInPublic true
set_option maxHeartbeats 1600000

open CategoryTheory Opposite FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver.LocalEquivalenceModules

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}
variable (f : X ⟶ Y) 

/-- The sieve on which a target arrow between source images admits a source lift. -/
private def liftedSectionSieve {x' x : X.total}
    (a : (toFunctor f).obj x' ⟶ (toFunctor f).obj x) : Sieve x' where
  arrows z k := ∃ l : z ⟶ x, (toFunctor f).map l = (toFunctor f).map k ≫ a
  downward_closed := fun {z w} k hk h ↦
    ⟨h ≫ hk.choose,
      ((toFunctor f).map_comp h hk.choose).trans
        ((congrArg (fun b ↦ (toFunctor f).map h ≫ b) hk.choose_spec).trans
          ((Category.assoc _ _ _).symm.trans
            (congrArg (fun b ↦ b ≫ a) ((toFunctor f).map_comp h k).symm)))⟩

end AlgebraicGeometry.GroupoidsOver.LocalEquivalenceModules

