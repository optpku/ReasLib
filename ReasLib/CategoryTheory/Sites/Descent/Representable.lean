/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.PreservesLimits
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import ReasLib.CategoryTheory.Sites.Sheaf.Hom
public import ReasLib.CategoryTheory.Sites.Descent.Slice

/-!
# Representable descent on a subcanonical site

The glued sheaf is the coequalizer of the two maps from the coproduct of pairwise-overlap
representables to the coproduct of the local representables.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.GrothendieckTopology.RepresentableDescent

variable {C : Type u} [Category.{v} C] [HasPullbacks C]
variable (J : GrothendieckTopology C) [J.Subcanonical]
variable {S : C} {I : Type (max u v)} {X : I → C} (p : ∀ i, X i ⟶ S)

/-- Binary products in a slice are the pullbacks of their structure morphisms. -/
instance overHasBinaryProducts : HasBinaryProducts (Over S) :=
  Over.ConstructProducts.over_binaryProduct_of_pullback

/-- A sheaf is locally representable along `p` when its product with each representable
`h_(X i)` is representable on the slice over `S`. -/
def locallyRepresentableAlong (p : ∀ i, X i ⟶ S) :
    ObjectProperty (Sheaf (J.over S) (Type (max u v))) :=
  fun F ↦ ∀ i, ((J.over S).uliftYoneda.{max u v}).essImage
    (Limits.prod ((J.over S).uliftYoneda.{max u v}.obj (Over.mk (p i))) F)

/-- The full subcategory of sheaves locally representable along `p`. -/
abbrev LocallyRepresentableAlong :=
  (locallyRepresentableAlong J p).FullSubcategory

/-- The object of `C` underlying the overlap of `X i` and `X j` over `S`. -/
abbrev overlapBaseObject (i j : I) : C := Limits.pullback (p i) (p j)

/-- The structural arrow from the overlap of `X i` and `X j` to `S`. -/
abbrev overlapToBase (i j : I) : overlapBaseObject p i j ⟶ S :=
  pullback.fst (p i) (p j) ≫ p i

end CategoryTheory.GrothendieckTopology.RepresentableDescent
