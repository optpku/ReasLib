/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Compactification.FixedInterior
public import ReasLib.AlgebraicGeometry.Scheme.FiniteTypeSeparatedOver
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.RightAdjoint.PlusModel
public import ReasLib.CategoryTheory.Adjunction.BaseChange.HorizontalComposition

/-!
# Proper ambient maps for composition of compactifications

For a compactification with fixed interior, `ambient` and `ambientMorphism`
give its ambient scheme and its proper map to the base. Given composable
maps of separated finite type schemes over a Noetherian base, one first
compactifies the second map. One then compactifies the first source over
that ambient scheme. The composite of the resulting ambient maps is proper
over the final target.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open Scheme.Compactification
open Compactification.Of
open Scheme.DerivedQCoh

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme.Compactification.Of

/-- The ambient scheme of a fixed-interior compactification. -/
abbrev ambient {S : Scheme.{u}} {X : Over S} (P : Of S X) : Scheme.{u} :=
  P.obj.right.left

/-- The proper ambient morphism of a fixed-interior compactification. -/
abbrev ambientMorphism {S : Scheme.{u}} {X : Over S} (P : Of S X) : ambient P ⟶ S :=
  P.obj.right.hom

/-- The composite of the two proper ambient morphisms is proper over the final base. -/
theorem compAmbient_isProper
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y Z : FiniteTypeSeparatedOver S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (P_g : Of Z.obj.left (Over.mk g.hom.left))
    (P_bar : Of P_g.obj.right.left (Over.mk (f.hom.left ≫ ι P_g))) :
    IsProper (P_bar.obj.right.hom ≫ P_g.obj.right.hom) := by
  letI : IsProper P_bar.obj.right.hom := P_bar.property.isProper
  letI : IsProper P_g.obj.right.hom := P_g.property.isProper
  infer_instance

namespace UpperShriekComparisonSystem

end UpperShriekComparisonSystem

namespace UpperShriekCompChoice

end UpperShriekCompChoice

namespace UpperShriekCompRefinement

end UpperShriekCompRefinement

namespace UpperShriekCompCommonRefinement

end UpperShriekCompCommonRefinement

end Scheme.Compactification.Of
end AlgebraicGeometry
