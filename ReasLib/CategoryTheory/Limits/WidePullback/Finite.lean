/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Pullbacks
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite wide pullbacks and pushouts

Pullbacks construct the wide pullback of every finite family, including the empty family: the
wide-pullback diagram still contains its common codomain in that case.  The instances are exposed
at the shape level.  We deliberately do not register the aggregate reverse implication
`HasPullbacks C → HasFiniteWidePullbacks C`, because Mathlib already infers pullbacks from finite
wide pullbacks and registering both directions would create a typeclass cycle.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w v u

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] {J : Type w}

namespace HasWidePullback

variable {B : C} {objs : J → C} {arrows : ∀ j, objs j ⟶ B}

/-- A chosen limiting cone extracted from explicit wide-pullback existence data. -/
noncomputable def limitCone (h : HasWidePullback B objs arrows) :
    LimitCone (WidePullbackShape.wideCospan B objs arrows) :=
  Classical.choice h.exists_limit

section Unop

variable {B : Cᵒᵖ} {objs : J → Cᵒᵖ} {arrows : ∀ j, objs j ⟶ B}

end Unop

end HasWidePullback

namespace HasWidePushout

variable {B : C} {objs : J → C} {arrows : ∀ j, B ⟶ objs j}

/-- A chosen colimiting cocone extracted from explicit wide-pushout existence data. -/
noncomputable def colimitCocone (h : HasWidePushout B objs arrows) :
    ColimitCocone (WidePushoutShape.wideSpan B objs arrows) :=
  Classical.choice h.exists_colimit

section Unop

variable {B : Cᵒᵖ} {objs : J → Cᵒᵖ} {arrows : ∀ j, B ⟶ objs j}

end Unop

end HasWidePushout

namespace HasPullbacks

namespace WidePullback

/-- Pullbacks give binary products in every slice, and the identity over the base gives the
terminal object, hence every slice has finite products. -/
@[stacks 018I "finite products in a slice from pullbacks"]
def overFiniteProducts (B : C) [HasPullbacks C] : HasFiniteProducts (Over B) :=
  @CategoryTheory.hasFiniteProducts_of_has_binary_and_terminal
    (Over B) _
    (Over.ConstructProducts.over_binaryProduct_of_pullback (C := C) (B := B))
    (Over.over_hasTerminal B)

/-- The finite-product existence data in a slice, specialized to an arbitrary finite indexing
type. -/
@[stacks 018I "finite products of arbitrary finite shape in a slice"]
def overFiniteShape (B : C) [HasPullbacks C] [Finite J] :
    HasLimitsOfShape (Discrete J) (Over B) :=
  @hasLimitsOfShape_discrete (Over B) _ (overFiniteProducts B) J _

/-- The discrete diagram in the slice whose objects are the spokes of a wide-pullback-shaped
diagram. -/
@[stacks 018I "slice diagram of wide-pullback spokes"]
def spokes (F : WidePullbackShape J ⥤ C) : Discrete J ⥤ Over (F.obj none) :=
  Discrete.functor fun j ↦ Over.mk (F.map (WidePullbackShape.Hom.term j))

/-- A chosen finite-product cone on the spokes of a finite wide-pullback-shaped diagram. -/
noncomputable def productCone [HasPullbacks C] [Finite J]
    (F : WidePullbackShape J ⥤ C) : LimitCone (spokes F) :=
  Classical.choice
    ((overFiniteShape (J := J) (F.obj none)).has_limit (spokes F)).exists_limit

/-- The finite-product cone on the spokes, regarded as a cone on the normalized wide cospan. -/
noncomputable def normalizedCone [HasPullbacks C] [Finite J]
    (F : WidePullbackShape J ⥤ C) :
    Cone (WidePullbackShape.wideCospan (F.obj none)
      (fun j ↦ F.obj (some j)) (fun j ↦ F.map (WidePullbackShape.Hom.term j))) :=
  Over.ConstructProducts.conesEquivInverseObj
    (F.obj none) (spokes F) (productCone F).cone

/-- The normalized cone is limiting because the cone equivalence sends finite products in the
slice to wide pullbacks in the ambient category. -/
noncomputable def normalizedConeIsLimit [HasPullbacks C] [Finite J]
    (F : WidePullbackShape J ⥤ C) : IsLimit (normalizedCone F) :=
  IsLimit.ofRightAdjoint
    (Over.ConstructProducts.conesEquiv (F.obj none) (spokes F)).toAdjunction
    (productCone F).isLimit

/-- The chosen cone on an arbitrary finite wide-pullback-shaped diagram, transported from its
normalized wide cospan. -/
@[stacks 018I "chosen finite wide-pullback cone from pullbacks"]
noncomputable def cone [HasPullbacks C] [Finite J]
    (F : WidePullbackShape J ⥤ C) : Cone F :=
  (Cone.postcompose (WidePullbackShape.diagramIsoWideCospan F).inv).obj
    (normalizedCone F)

/-- The chosen finite wide-pullback cone constructed from pullbacks is limiting. -/
noncomputable def coneIsLimit [HasPullbacks C] [Finite J]
    (F : WidePullbackShape J ⥤ C) : IsLimit (cone F) :=
  (IsLimit.postcomposeInvEquiv
    (WidePullbackShape.diagramIsoWideCospan F) (normalizedCone F)).symm
      (normalizedConeIsLimit F)

/-- The explicit limit cone owner for a finite wide-pullback-shaped diagram in a category with
pullbacks. -/
@[stacks 018I "finite wide-pullback limit cone from pullbacks"]
noncomputable def limitCone [HasPullbacks C] [Finite J]
  (F : WidePullbackShape J ⥤ C) : LimitCone F where
  cone := cone F
  isLimit := coneIsLimit F

end WidePullback

/-- Every finite wide-pullback-shaped diagram has a limit whenever the ambient category has
pullbacks. -/
@[stacks 018I "finite wide pullbacks from pullbacks"]
instance (priority := 100) widePullbackShape [HasPullbacks C] [Finite J] :
    HasLimitsOfShape (WidePullbackShape J) C where
  has_limit F := HasLimit.mk (WidePullback.limitCone F)

end HasPullbacks

namespace HasPushouts

namespace WidePushout

/-- Finite wide-pullback limits in the opposite category, reindexed by the wide-shape duality. -/
@[stacks 016N "opposite finite wide-pullback limits for wide pushouts"]
def oppositeLimits [HasPushouts C] [Finite J] :
    HasLimitsOfShape (WidePushoutShape J)ᵒᵖ Cᵒᵖ :=
  hasLimitsOfShape_of_equivalence (widePushoutShapeOpEquiv J).symm

end WidePushout

/-- Every finite wide-pushout-shaped diagram has a colimit whenever the ambient category has
pushouts. -/
@[stacks 016N "finite wide pushouts from pushouts"]
instance (priority := 100) widePushoutShape [HasPushouts C] [Finite J] :
    HasColimitsOfShape (WidePushoutShape J) C where
  has_colimit F :=
    @hasColimit_of_hasLimit_op (C := C) _ (J := WidePushoutShape J) _ F
      ((WidePushout.oppositeLimits (C := C) (J := J)).has_limit F.op)

end HasPushouts

end CategoryTheory.Limits
