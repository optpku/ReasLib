/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Topology.Sheaves.Functors
public import ReasLib.CategoryTheory.Abelian.FunctorialInjectives.Grothendieck
public import ReasLib.Topology.Category.TopCat.Subset
public import ReasLib.Topology.Sheaf.Pushforward
public import ReasLib.Topology.Sheaf.Subset.General
public import ReasLib.Topology.Sheaf.Support
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import ReasLib.CategoryTheory.Sites.Cohomology.Map
public import ReasLib.Topology.Sheaves.Pullback.Composition
public import ReasLib.CategoryTheory.Functor.Exactness.Additive
public import ReasLib.Topology.Sheaves.Abelian
public import ReasLib.Topology.Sheaves.Pullback.FreeAbelianYoneda
public import ReasLib.Topology.Sheaf.GlobalSections.ConstantInteger
public import ReasLib.Topology.Sheaves.Abelian.Sheafification

/-!
# Constant integer sheaves on a closed union

This module constructs the maps of the closed-union sequence for the constant
integer sheaf. The first map restricts to the two pushed-forward constant
integer sheaves on the pieces. The second map takes the difference of their
restrictions to the intersection. The constructions are defined for arbitrary
subsets of the ambient space.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace Opposite

universe u

noncomputable section

namespace TopCat.Sheaf.ClosedUnion

variable {X : TopCat.{u}}

/-- The inclusion of subspaces induced by an inclusion of subsets. -/
def subsetInclusionOfLe {A B : Set X} (h : A ⊆ B) :
    subsetSpace A ⟶ subsetSpace B :=
  ofHom (ContinuousMap.inclusion h)

/-- Direct image of the constant integer sheaf along a subset inclusion. -/
abbrev integerPushforward (S : Set X) : X.Sheaf AddCommGrpCat.{u} :=
  (pushforward AddCommGrpCat.{u} (subsetInclusion S)).obj
    (constantIntegerSheaf (subsetSpace S))

/-- The canonical map from the constant integer sheaf on the target to the pushforward of the
constant integer sheaf on the source, determined by the distinguished global section `1`. -/
def toPushforward {Y : TopCat.{u}} (f : Y ⟶ X) :
    constantIntegerSheaf X ⟶
      (pushforward AddCommGrpCat.{u} f).obj (constantIntegerSheaf Y) :=
  (constantIntegerHomEquivTopSection X
      ((pushforward AddCommGrpCat.{u} f).obj (constantIntegerSheaf Y))).symm
    (CategoryTheory.Sheaf.constantIntegerSheafOne
      (Opens.grothendieckTopology Y) (op (⊤ : Opens Y)))

/-- The first map of the closed-union sequence, sending the constant integer sheaf on `X` into
the biproduct of the two closed-subset pushforwards. -/
def toSum (Y Z : Set X) :
    constantIntegerSheaf X ⟶ integerPushforward Y ⊞ integerPushforward Z :=
  biprod.lift (toPushforward (subsetInclusion Y)) (toPushforward (subsetInclusion Z))

/-- Restriction of pushed-forward constant integer sheaves along an inclusion of subsets. -/
def restrictIntegerPushforward {A B : Set X} (h : A ⊆ B) :
    integerPushforward B ⟶ integerPushforward A :=
  (pushforward AddCommGrpCat.{u} (subsetInclusion B)).map
    (toPushforward (subsetInclusionOfLe h))

/-- The second map of the closed-union sequence, the difference of the two restrictions to
`Y ∩ Z`. -/
def fromSum (Y Z : Set X) :
    integerPushforward Y ⊞ integerPushforward Z ⟶ integerPushforward (Y ∩ Z) :=
  biprod.desc (restrictIntegerPushforward (Set.inter_subset_left : Y ∩ Z ⊆ Y))
    (-restrictIntegerPushforward (Set.inter_subset_right : Y ∩ Z ⊆ Z))

end TopCat.Sheaf.ClosedUnion

end
