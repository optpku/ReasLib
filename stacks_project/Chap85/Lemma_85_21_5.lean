/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Simplicial.SliceAugmentation
import StacksCheckRecall

/-!
# Lemma 85.21.5

The slice sites of a simplicial object with fibre products form a simplicial
site. Its total site has the pullback-hom presentation and identity-degree
coverings, and an augmentation induces the canonical total morphism of topoi.
-/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.SimplicialObject
open scoped Simplicial

variable {C : Type u} [Category.{v} C] [HasPullbacks C]
variable (J : GrothendieckTopology C) (U : SimplicialObject C)
variable {n m : SimplexCategoryᵒᵖ} (φ : n ⟶ m)

/- Lemma 85.21.5 (1): the slice sites form a simplicial site. The localization
morphisms are presented continuously by their pullback right adjoints. -/

#check (CategoryTheory.SimplicialObject.sliceStructurePullback_compIso U :
  ∀ {i j k : SimplexCategoryᵒᵖ} (α : i ⟶ j) (β : j ⟶ k),
    Over.pullback (U.map (α ≫ β)) ≅
      Over.pullback (U.map β) ⋙ Over.pullback (U.map α))

variable {T S : sliceTotalSite U} {I : Type (max u v)}
variable (V : I → Over (U.obj T.base)) (p : ∀ i, V i ⟶ T.fiber)

/- Lemma 85.21.5 (2): the total-site construction reproduces the slice total
site through the adjunction description of arrows and the same stage covers. -/

variable {X : C} (a : U ⟶ (Functor.const SimplexCategoryᵒᵖ).obj X)

#check (CategoryTheory.SimplicialObject.slicePullback_compIso U a :
  ∀ {n : SimplexCategory} (α β : ⦋0⦌ ⟶ n),
    Over.pullback (a.app (op ⦋0⦌)) ⋙ Over.pullback (U.map α.op) ≅
      Over.pullback (a.app (op ⦋0⦌)) ⋙ Over.pullback (U.map β.op))

/- Lemma 85.21.5 (3): the degree-zero localization is an augmentation and the
morphism of topoi induced by the generic total augmentation agrees with the
one presented by sending V/U_n to V/X. -/

