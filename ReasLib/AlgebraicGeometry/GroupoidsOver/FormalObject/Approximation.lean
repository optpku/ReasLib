/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import ReasLib.AlgebraicGeometry.GroupoidsOver.CompleteLocalObject
public import ReasLib.AlgebraicGeometry.GroupoidsOver.FormalObject.Category

/-! # Approximation by maximal-adic restrictions

Cartesian restriction along the positive maximal-adic quotients defines a functor
from complete local objects with local morphisms to formal objects.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor IsLocalRing

noncomputable section

universe u v

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} [IsLocallyNoetherian S]

namespace FormalObject

variable {X : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, v} (Over S)}

/-- Restriction of an object along `Spec(R ⧸ m^{n+1}) ⟶ Spec(R)`. -/
def restrictionObj (x : CompleteLocalObject X) (n : ℕ) : X.total :=
  IsPreFibered.pullbackObj x.over_obj (x.base.truncationOverHom n)

/-- Cartesian lift of restriction along `Spec(R ⧸ m^{n+1}) ⟶ Spec(R)`. -/
def restrictionHom (x : CompleteLocalObject X) (n : ℕ) :
    restrictionObj x n ⟶ x.object :=
  IsPreFibered.pullbackMap x.over_obj (x.base.truncationOverHom n)

/-- Restriction of `x` to stage `n` is cartesian over `truncationOverHom`. -/
theorem restrictionHom_isCartesian (x : CompleteLocalObject X) (n : ℕ) :
    X.p.IsCartesian (x.base.truncationOverHom n) (restrictionHom x n) :=
  IsPreFibered.pullbackMap.IsCartesian x.over_obj (x.base.truncationOverHom n)

/-- Restriction of `x` to stage `n` is strongly cartesian. -/
theorem restrictionHom_isStronglyCartesian (x : CompleteLocalObject X) (n : ℕ) :
    X.p.IsStronglyCartesian (x.base.truncationOverHom n) (restrictionHom x n) :=
  @IsFibered.isStronglyCartesian_of_isCartesian _ _ _ _ X.p inferInstance _ _
    (x.base.truncationOverHom n) _ _ (restrictionHom x n) (restrictionHom_isCartesian x n)

/-- Stage `n` of the restricted system lies over `Spec(R ⧸ m^{n+1})`. -/
theorem restrictionObj_over (x : CompleteLocalObject X) (n : ℕ) :
    X.p.obj (restrictionObj x n) = x.base.stageOver n :=
  IsPreFibered.pullbackObj_proj x.over_obj (x.base.truncationOverHom n)

/-- Successor comparison between chosen maximal-adic restrictions. -/
def restrictionStep (x : CompleteLocalObject X) (n : ℕ) :
    restrictionObj x n ⟶ restrictionObj x (n + 1) :=
  @IsStronglyCartesian.map _ _ _ _ X.p _ _ _ _
    (x.base.truncationOverHom (n + 1)) (restrictionHom x (n + 1))
    (restrictionHom_isStronglyCartesian x (n + 1)) _ _ _ _
    (x.base.truncationOverHom_comp n) (restrictionHom x n)
    (restrictionHom_isCartesian x n).toIsHomLift

/-- Successor comparisons lift the canonical maps of truncated spectra. -/
theorem restrictionStep_isHomLift (x : CompleteLocalObject X) (n : ℕ) :
    X.p.IsHomLift (x.base.stageHom n) (restrictionStep x n) :=
  @IsStronglyCartesian.map_isHomLift _ _ _ _ X.p _ _ _ _
    (x.base.truncationOverHom (n + 1)) (restrictionHom x (n + 1))
    (restrictionHom_isStronglyCartesian x (n + 1)) _ _ _ _
    (x.base.truncationOverHom_comp n) (restrictionHom x n)
    (restrictionHom_isCartesian x n).toIsHomLift

/-- Formal object obtained by restricting `x` along all truncations
`Spec(R ⧸ m^{n+1}) ⟶ Spec(R)`. -/
def restriction (x : CompleteLocalObject X) : FormalObject X :=
  of x.base (restrictionObj x) (restrictionStep x)
    (fun n ↦ IsPreFibered.pullbackObj_proj x.over_obj (x.base.truncationOverHom n))
    (restrictionStep_isHomLift x)

/-- Stage objects of `restriction x` are the chosen cartesian restrictions. -/
theorem restriction_family (x : CompleteLocalObject X) (n : ℕ) :
    (restriction x).objects n = restrictionObj x n := rfl

/-- Successor maps of `restriction x` are the transitivity comparisons. -/
theorem restriction_step (x : CompleteLocalObject X) (n : ℕ) :
    (restriction x).step n = restrictionStep x n := rfl

/-- The restricted composite lifts the corresponding composite of base maps. -/
theorem approximationApp_isHomLift {x y : CompleteLocalObject X}
    (f : CompleteLocalObject.Hom x y) (n : ℕ) :
    X.p.IsHomLift (x.base.truncationOverHom n ≫ CompleteLocalObject.overHom f.hom)
      (restrictionHom x n ≫ f.hom) :=
  @IsHomLift.comp _ _ _ _ X.p _ _ _ _ _ _ (x.base.truncationOverHom n)
    (CompleteLocalObject.overHom f.hom) (restrictionHom x n) f.hom
    (restrictionHom_isCartesian x n).toIsHomLift
    (CompleteLocalObject.overHom_isHomLift f.hom)

end FormalObject

namespace FormalObject

variable {X : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, v} (Over S)}

end FormalObject

end AlgebraicGeometry.GroupoidsOver
