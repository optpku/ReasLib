/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Point.Refinement.Saturation.Scheduled.Prefix.Successor.Gluing

/-!
# Computations for gluing successor extensions

This file exposes the old-stage, successor-stage, transition, base-leg,
restriction, and realization formulas for `SuccExtension.toDiagram` and
`SuccExtension.toPrefix`.
-/

@[expose] public section

open CategoryTheory Limits

universe u v q r r' z

noncomputable section

namespace CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
namespace OrderedRefinement
namespace Saturation
namespace Stage.Scheduled.OpenPrefix.SuccExtension

variable {C : Type u} [Category.{v} C]
variable {ι : Type r} [Preorder ι]
variable {J : GrothendieckTopology C}
variable {S : ιᵒᵖ ⥤ C}
variable [LocallySmall.{q} C]
variable [EssentiallySmall.{q} ιᵒᵖ]
variable [HasColimitsOfShape (EssentiallySmallFiber.fiber S).Elementsᵒᵖ (Type q)]
variable {P : Cᵒᵖ ⥤ Type q}
variable {x y : (EssentiallySmallFiber.presheafFiber S).obj P}
variable {M : Type z} [LinearOrder M]

variable [SuccOrder (WithTop (WithBot M))]
variable {cut : WithTop (WithBot M)}

namespace underFunctor.obj

end underFunctor.obj

namespace underHom

end underHom

namespace toDiagram

end toDiagram

namespace toDiagram.stage

end toDiagram.stage

namespace toDiagram.hom

end toDiagram.hom

namespace toDiagram.fromBase

end toDiagram.fromBase

namespace restrictionIso

end restrictionIso

namespace toPrefix

end toPrefix

namespace toPrefix.fromBase

end toPrefix.fromBase

namespace toPrefix

end toPrefix

end Stage.Scheduled.OpenPrefix.SuccExtension
end Saturation
end OrderedRefinement
end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
