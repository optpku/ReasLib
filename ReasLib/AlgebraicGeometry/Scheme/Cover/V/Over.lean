/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.AlgebraicGeometry.Scheme.Cover.V.Covering
public import ReasLib.AlgebraicGeometry.Scheme.Cover.V.ProH
public import ReasLib.AlgebraicGeometry.Scheme.Limit.Preservation
public import ReasLib.AlgebraicGeometry.Scheme.Sites.H.Presentation
public import ReasLib.CategoryTheory.Sites.Family.Sheaf

/-!
# Relative V-sheaf condition

This module owns the family-level V-sheaf condition for set-valued
presheaves on schemes over a fixed base, together with the Zariski plus
singleton standard-V tests and the implication from h-sheaves that preserve
directed affine limits.
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace AlgebraicGeometry
namespace Scheme.Over

/-- A presheaf on schemes over `S` satisfies the sheaf property for the V
topology when it satisfies the fixed-family sheaf condition for every V
covering in `Over S`. -/
abbrev satisfiesVSheafProperty (S : Scheme.{u}) (F : (Over S)ᵒᵖ ⥤ Type v) :
    Prop :=
  ∀ {ι : Type w} {T : Over S} (family : ι → Over S) (map : ∀ i, family i ⟶ T),
    IsVCovering T.left (fun i ↦ (family i).left) (fun i ↦ (map i).left) →
      Presheaf.IsSheafForFamily F family map

/-- A presheaf on schemes over `S` satisfies the singleton standard V sheaf
condition when it does so for each affine one-chart family. -/
abbrev satisfiesStandardVSingletonSheafProperty (S : Scheme.{u})
    (F : (Over S)ᵒᵖ ⥤ Type v) : Prop :=
  ∀ {U V : Over S} [IsAffine U.left] [IsAffine V.left] (f : V ⟶ U),
    AffineFamilyOver.IsStandardVCover
        (AffineFamilyOver.singleton f.left inferInstance) →
      Presieve.IsSheafFor F (Presieve.singleton f)

end Scheme.Over
end AlgebraicGeometry
