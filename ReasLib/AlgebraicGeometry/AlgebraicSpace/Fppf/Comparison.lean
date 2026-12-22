/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.MorphismOfSites
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LocallyOfFinitePresentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.IdentityRelocalization

/-!
# Fppf and étale comparison morphisms

The identity on the big slice site induces comparison from fppf to étale
sheaves. Composing with the big-to-small étale morphism gives comparison
to the small étale topos.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open scoped MorphismOfTopoiIn

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace Fppf

variable {S : Scheme.{u}}

/-- The opposite identity functor admits left Kan extensions of type-valued
presheaves. -/
instance epsilon_op_hasLeftKanExtension (X : AlgebraicSpace S)
    (P : (Over X)ᵒᵖ ⥤ Type (u + 1)) :
    (𝟭 (Over X)).op.HasLeftKanExtension P :=
  Functor.HasLeftKanExtension.mk P P.leftUnitor.inv

end Fppf

namespace Etale.SmallToBig

variable {S : Scheme.{u}}

end Etale.SmallToBig

end AlgebraicGeometry.AlgebraicSpace

end

end
