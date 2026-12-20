/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Geometry.RingedSpace.OpenImmersion
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Restriction to open subspaces

This file owns the canonical morphisms between nested open restrictions and characterizes
restriction of a locally ringed-space morphism to compatible opens. The canonical maps are
explicit open-immersion lifts; proposition-valued statements record their factorization,
uniqueness, and functorial laws.
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.LocallyRingedSpace

open CategoryTheory TopologicalSpace

/-- The canonical morphism from the restriction to `U` to the restriction to a larger open `V`. -/
@[stacks 01HI "nested open restriction"]
noncomputable def homOfLE {X : LocallyRingedSpace.{u}} {U V : Opens X} (h : U ≤ V) :
    X.restrict U.isOpenEmbedding ⟶ X.restrict V.isOpenEmbedding :=
  IsOpenImmersion.lift
    (X.ofRestrict V.isOpenEmbedding)
    (X.ofRestrict U.isOpenEmbedding)
    (fun _ ⟨y, hy⟩ ↦ ⟨⟨y.1, h y.2⟩, hy⟩)

namespace homOfLE

end homOfLE

/-- The canonical morphism from the restriction to `U ⊓ V` to the restriction to `U`. -/
@[stacks 01HI "left overlap restriction"]
noncomputable abbrev overlapToLeft {X : LocallyRingedSpace.{u}} (U V : Opens X) :
    X.restrict (U ⊓ V).isOpenEmbedding ⟶ X.restrict U.isOpenEmbedding :=
  homOfLE inf_le_left

/-- The canonical morphism from the restriction to `U ⊓ V` to the restriction to `V`. -/
@[stacks 01HI "right overlap restriction"]
noncomputable abbrev overlapToRight {X : LocallyRingedSpace.{u}} (U V : Opens X) :
    X.restrict (U ⊓ V).isOpenEmbedding ⟶ X.restrict V.isOpenEmbedding :=
  homOfLE inf_le_right

end AlgebraicGeometry.LocallyRingedSpace

namespace AlgebraicGeometry.LocallyRingedSpace.Hom

open CategoryTheory TopologicalSpace

variable {X Y : LocallyRingedSpace.{u}}

/-- The inverse image of an open subset along a locally ringed-space morphism. -/
@[stacks 01HI "inverse-image open"]
abbrev preimageOpen (f : X ⟶ Y) (V : Opens Y) : Opens X :=
  (Opens.map f.base).obj V

/-- A morphism between open restrictions is a restriction of `f` when its composite with the
target-open inclusion is the ambient composite through `f`. -/
@[stacks 01HI "restriction to open subspaces"]
def IsOpenRestriction (f : X ⟶ Y) (U : Opens X) (V : Opens Y)
    (fUV : X.restrict U.isOpenEmbedding ⟶ Y.restrict V.isOpenEmbedding) : Prop :=
  fUV ≫ Y.ofRestrict V.isOpenEmbedding =
    X.ofRestrict U.isOpenEmbedding ≫ f

/-- The canonical restriction of a morphism on a source open through an arbitrary target open
immersion containing its image. -/
@[stacks 01HI "restriction through an open immersion"]
noncomputable def restrictToOpenImmersion
    {T : LocallyRingedSpace.{u}} (f : X ⟶ Y) (U : Opens X) (j : T ⟶ Y)
    [IsOpenImmersion j]
    (hU : Set.range ((X.ofRestrict U.isOpenEmbedding ≫ f).base) ⊆
      Set.range j.base) :
    X.restrict U.isOpenEmbedding ⟶ T :=
  IsOpenImmersion.lift j (X.ofRestrict U.isOpenEmbedding ≫ f) hU

namespace restrictToOpenImmersion

end restrictToOpenImmersion

/-- The canonical restriction of `f : X ⟶ Y` from `U` to `V`, obtained by specializing
`restrictToOpenImmersion` to the standard target-open inclusion. -/
@[stacks 01HI "canonical restriction to open subspaces"]
noncomputable def restrictToOpen (f : X ⟶ Y) (U : Opens X) (V : Opens Y)
    (hUV : U ≤ f.preimageOpen V) :
    X.restrict U.isOpenEmbedding ⟶ Y.restrict V.isOpenEmbedding :=
  f.restrictToOpenImmersion U (Y.ofRestrict V.isOpenEmbedding)
    (fun _ ⟨x, hx⟩ ↦ ⟨⟨f.base x.1, hUV x.2⟩, hx⟩)

namespace restrictToOpen

end restrictToOpen

/-- The canonical restriction of `f` to the inverse image of `V`. -/
@[stacks 01HI "restriction to an inverse-image open"]
noncomputable abbrev restrictToPreimageOpen (f : X ⟶ Y) (V : Opens Y) :
    X.restrict (f.preimageOpen V).isOpenEmbedding ⟶
      Y.restrict V.isOpenEmbedding :=
  f.restrictToOpen (f.preimageOpen V) V le_rfl

namespace restrictToPreimageOpen

end restrictToPreimageOpen

end AlgebraicGeometry.LocallyRingedSpace.Hom
