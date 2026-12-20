/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
public import Mathlib.Topology.Sheaves.Sheaf
public import Mathlib.Topology.Sheaves.Presheaf
public import Mathlib.Topology.Sheaves.Stalks
public import ReasLib.Topology.Sheaves.Basis.Neighborhoods
public import ReasLib.Topology.Sheaves.Basis.Cover

/-!
# Comparison of sheaves on a basis with sheaves on the ambient space

This file exposes the dense-subsite equivalence, its extension and restriction functors, and the
induced comparison of stalks.
-/

@[expose] public section

open CategoryTheory Limits Opposite TopologicalSpace TopCat TopCat.Presheaf Functor.Final

noncomputable section

universe u v w

set_option backward.isDefEq.respectTransparency false

section Comparison

variable {X : TopCat.{w}}
variable {C : Type u} [Category.{v} C]
variable {B : Set (Opens X)}

namespace BasisSheaf

end BasisSheaf

namespace BasisSiteSheaf

variable {hB : Opens.IsBasis B}

/-- The underlying presheaf of a sheaf on the basis `B`. -/
abbrev presheaf (F : BasisSiteSheaf C B) : (BasisOpen B)ᵒᵖ ⥤ C :=
  F.1

/-- Size-indexed completeness supplies the structured-arrow limits used by extension from a
topological basis. -/
instance instHasLimitsOfShapeStructuredArrow
    (B : Set (Opens X)) [HasLimitsOfSize.{w, w} C] :
    ∀ U : (Opens X)ᵒᵖ,
      HasLimitsOfShape (StructuredArrow U (basisOpenInclusion B).op) C :=
  fun _ ↦ HasLimitsOfSize.has_limits_of_shape
    (C := C) (StructuredArrow _ (basisOpenInclusion B).op)

variable [∀ U : (Opens X)ᵒᵖ, HasLimitsOfShape (StructuredArrow U (basisOpenInclusion B).op) C]

/-- The diagram of sections of a basis sheaf over basis opens containing `x`. -/
abbrev stalkDiagram (F : BasisSiteSheaf C B) (x : X) :
    (BasisOpenNhds B x)ᵒᵖ ⥤ C :=
  (basisOpenNhdsInclusion B x).op ⋙ F.presheaf

-- Proof sketch: this is the componentwise naturality of the unit transformation of the
-- dense-subsite comparison equivalence, rewritten using the explicit description of `F.extend` on
-- basis opens.

-- Proof sketch: this is the componentwise naturality of the inverse of the unit transformation of
-- the dense-subsite comparison equivalence.

-- Proof sketch: these are the componentwise inverse identities of the unit isomorphism of the
-- dense-subsite comparison equivalence.

-- Proof sketch: these are the componentwise inverse identities of the unit isomorphism of the
-- dense-subsite comparison equivalence.

end BasisSiteSheaf

namespace BasisSheaf

variable [∀ U : (Opens X)ᵒᵖ,
  HasLimitsOfShape (StructuredArrow U (basisOpenInclusion B).op) (Type v)]

end BasisSheaf

end Comparison

section Stalks

variable {X : TopCat.{v}}
variable {C : Type u} [Category.{v} C]
variable {B : Set (Opens X)}
variable {hB : Opens.IsBasis B}
variable [∀ U : (Opens X)ᵒᵖ, HasLimitsOfShape (StructuredArrow U (basisOpenInclusion B).op) C]
variable [HasColimits C]

namespace BasisSiteSheaf

/-- The stalk of a sheaf on the basis `B` at `x`, computed as the colimit over basis
neighborhoods of `x`. -/
abbrev stalk (F : BasisSiteSheaf C B) (x : X) : C :=
  colimit (F.stalkDiagram x)

end BasisSiteSheaf

namespace BasisSiteSheaf

-- Proof sketch: the unit isomorphism of the dense-subsite comparison identifies `F` with the
-- restriction of `F.extend` to basis opens, giving a comparison between the two basis-neighborhood
-- diagrams. Since basis neighborhoods are final in all neighborhoods of `x`, the induced colimit
-- map from `F.stalk x` to `F.extend.presheaf.stalk x` is an isomorphism.

end BasisSiteSheaf

end Stalks
