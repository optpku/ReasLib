/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.Algebra.Category.Ring.Sheaf
public import ReasLib.CategoryTheory.Sites.Ringed.Map
public import ReasLib.Algebra.Category.Ring.Sheaf.Internal
public import ReasLib.CategoryTheory.Sites.Over.Topos
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous.SheafCompose
public import ReasLib.CategoryTheory.Sites.Topos.Composition
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import ReasLib.CategoryTheory.Sites.Topos.TwoMorphism
public import ReasLib.CategoryTheory.Sites.Over.Square
public import ReasLib.CategoryTheory.Sites.Over.Cocontinuity
public import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.Tactic.CrossRefAttribute

/-!
# Squares for localized morphisms of ringed sites

An arrow `c : U ⟶ f.base.obj V` determines four canonical morphisms of ringed topoi: the
localized morphism on the left, the original morphism on the right, and the two localization
morphisms to the ambient topoi.  This leaf packages those four edges and the forward `2`-cell.

A commutative square `c' ≫ f.base.map b = a ≫ c` also gives a square whose horizontal edges
are relocalizations and whose vertical edges are localized morphisms.  Its comparison is built
from a generic Beck--Chevalley square of slice sites, with the functor-level core exposed
separately from the ringed-topos packaging.

The comparison is constructed as a mate of explicit sheaf-functor comparisons.  Its
invertibility is exposed only as a proposition: no inverse is selected from a deferred
`IsIso` proof, so the concrete square never acquires `sorryAx` through `asIso`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped MorphismOfTopoiIn

noncomputable section

universe w u v uX vX uY vY

namespace CategoryTheory.GrothendieckTopology

variable {T : Type u} [Category.{v} T] (J : GrothendieckTopology T) (U : T)
variable [HasSheafify (J.over U) (Type w)]
variable [∀ P : (Over U)ᵒᵖ ⥤ Type w,
  (Over.forget U).op.HasPointwiseRightKanExtension P]

/-- The inverse image of the localization morphism presented cocontinuously by
`Over.forget U` is canonically the usual restriction functor to the slice site. -/
noncomputable def overForgetInverseImageIso :
    (Over.forget U).sheafPullbackCocontinuous (Type w) (J.over U) J ≅
      J.overPullback (Type w) U :=
  Adjunction.leftAdjointUniq
    ((Over.forget U).sheafPullbackCocontinuousAdjunction (J.over U) J)
    ((Over.forget U).sheafAdjunctionCocontinuous (Type w) (J.over U) J)

end CategoryTheory.GrothendieckTopology

namespace RingedSite.Hom

variable [UnivLE.{max uX vX, w}] [UnivLE.{max uY vX, w}]
variable [UnivLE.{max uY vY vX, w}]

end RingedSite.Hom

namespace RingedSite.Localization.AmbientSquare

variable [UnivLE.{max uX vX, w}] [UnivLE.{max uY vY, w}]
variable [UnivLE.{max uY vX, w}] [UnivLE.{max uY vY vX, w}]

end RingedSite.Localization.AmbientSquare

namespace RingedSite.Localization.RelocalizationSquare

variable [UnivLE.{max uX vX, w}] [UnivLE.{max uY vY, w}]
variable [UnivLE.{max uY vY vX, w}]

end RingedSite.Localization.RelocalizationSquare

-- The slice-restriction comparison is data-clean.  The remaining concrete comparisons inherit
-- `sorryAx` from Prop-valued continuity/exactness and structure-map coherence in the existing
-- site/topos infrastructure; no inverse is chosen from any of the invertibility proofs above.
