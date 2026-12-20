/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Functor.LeftKanExtension.Map
public import ReasLib.CategoryTheory.Functor.RightKanExtension.Map
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 0183

# Pointwise Kan extensions of truncated simplicial objects

This leaf owns the full-inclusion coskeleton and skeleton predicates, their chosen objects, and
the universal map APIs. It is independent of finite (co)limit existence instances.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

noncomputable section

universe u v

namespace CategoryTheory.SimplicialObject.Truncated

/-- A truncated simplicial object admits its `n`-coskeleton. -/
@[stacks 0183 "existence of an objectwise coskeleton"]
abbrev HasCoskeleton {C : Type u} [Category.{v} C] {n : ℕ}
    (U : SimplicialObject.Truncated C n) : Prop :=
  (SimplexCategory.Truncated.inclusion n).op.HasRightKanExtension U

/-- A truncated simplicial object admits its `n`-coskeleton as a pointwise right Kan
extension. -/
@[stacks 0183 "pointwise construction of an objectwise coskeleton"]
abbrev HasPointwiseCoskeleton {C : Type u} [Category.{v} C] {n : ℕ}
    (U : SimplicialObject.Truncated C n) : Prop :=
  (SimplexCategory.Truncated.inclusion n).op.HasPointwiseRightKanExtension U

/-- A truncated simplicial object admits its `n`-skeleton. -/
@[stacks 018N "existence of an objectwise skeleton"]
abbrev HasSkeleton {C : Type u} [Category.{v} C] {n : ℕ}
    (U : SimplicialObject.Truncated C n) : Prop :=
  (SimplexCategory.Truncated.inclusion n).op.HasLeftKanExtension U

/-- A truncated simplicial object admits its `n`-skeleton as a pointwise left Kan extension. -/
@[stacks 018N "pointwise construction of an objectwise skeleton"]
abbrev HasPointwiseSkeleton {C : Type u} [Category.{v} C] {n : ℕ}
    (U : SimplicialObject.Truncated C n) : Prop :=
  (SimplexCategory.Truncated.inclusion n).op.HasPointwiseLeftKanExtension U

/-- The chosen objectwise coskeleton of a truncated simplicial object. -/
@[stacks 0181 "chosen objectwise coskeleton"]
protected noncomputable abbrev coskeleton {C : Type u} [Category.{v} C] {n : ℕ}
    (U : SimplicialObject.Truncated C n) [U.HasCoskeleton] : SimplicialObject C :=
  (SimplexCategory.Truncated.inclusion n).op.rightKanExtension U

/-- The chosen objectwise skeleton of a truncated simplicial object. -/
@[stacks 018N "chosen objectwise skeleton"]
protected noncomputable abbrev skeleton {C : Type u} [Category.{v} C] {n : ℕ}
    (U : SimplicialObject.Truncated C n) [U.HasSkeleton] : SimplicialObject C :=
  (SimplexCategory.Truncated.inclusion n).op.leftKanExtension U

namespace coskeleton

/-- The counit of the chosen objectwise coskeleton of `U`. -/
@[stacks 0181 "chosen objectwise coskeleton counit"]
noncomputable def counit {C : Type u} [Category.{v} C] {n : ℕ}
    (U : SimplicialObject.Truncated C n) [U.HasCoskeleton] :
    (SimplexCategory.Truncated.inclusion n).op ⋙ U.coskeleton ⟶ U :=
  (SimplexCategory.Truncated.inclusion n).op.rightKanExtensionCounit U

/-- The universal lift from a simplicial object to a chosen objectwise coskeleton. -/
@[stacks 0181 "lift to a chosen objectwise coskeleton"]
noncomputable def lift {C : Type u} [Category.{v} C] {n : ℕ}
    (U : SimplicialObject.Truncated C n) [U.HasCoskeleton]
    (V : SimplicialObject C)
    (f : (SimplexCategory.Truncated.inclusion n).op ⋙ V ⟶ U) :
    V ⟶ U.coskeleton :=
  Functor.RightKanExtension.lift
    (SimplexCategory.Truncated.inclusion n).op U V f

/-- The universal Hom-equivalence of a chosen objectwise coskeleton. -/
@[stacks 0181 "Hom equivalence for a chosen objectwise coskeleton"]
noncomputable def homEquiv {C : Type u} [Category.{v} C] {n : ℕ}
    (U : SimplicialObject.Truncated C n) [U.HasCoskeleton]
    (V : SimplicialObject C) :
    (V ⟶ U.coskeleton) ≃
      ((SimplexCategory.Truncated.inclusion n).op ⋙ V ⟶ U) :=
  Functor.RightKanExtension.homEquiv
    (SimplexCategory.Truncated.inclusion n).op U V

/-- The morphism of chosen objectwise coskeletons induced by a truncated simplicial morphism. -/
@[stacks 018C "map between chosen objectwise coskeletons"]
noncomputable abbrev map {C : Type u} [Category.{v} C] {n : ℕ}
    {U V : SimplicialObject.Truncated C n} [U.HasCoskeleton] [V.HasCoskeleton]
    (f : U ⟶ V) : U.coskeleton ⟶ V.coskeleton :=
  Functor.RightKanExtension.map
    (SimplexCategory.Truncated.inclusion n).op f

end coskeleton

namespace skeleton

/-- The unit of the chosen objectwise skeleton of `U`. -/
@[stacks 018N "chosen objectwise skeleton unit"]
noncomputable def unit {C : Type u} [Category.{v} C] {n : ℕ}
    (U : SimplicialObject.Truncated C n) [U.HasSkeleton] :
    U ⟶ (SimplexCategory.Truncated.inclusion n).op ⋙ U.skeleton :=
  (SimplexCategory.Truncated.inclusion n).op.leftKanExtensionUnit U

/-- The universal descent map from a chosen objectwise skeleton. -/
@[stacks 018N "descent from a chosen objectwise skeleton"]
noncomputable def desc {C : Type u} [Category.{v} C] {n : ℕ}
    (U : SimplicialObject.Truncated C n) [U.HasSkeleton]
    (V : SimplicialObject C)
    (f : U ⟶ (SimplexCategory.Truncated.inclusion n).op ⋙ V) :
    U.skeleton ⟶ V :=
  Functor.LeftKanExtension.desc
    (SimplexCategory.Truncated.inclusion n).op U V f

/-- The universal Hom-equivalence of a chosen objectwise skeleton. -/
@[stacks 018N "Hom equivalence for a chosen objectwise skeleton"]
noncomputable def homEquiv {C : Type u} [Category.{v} C] {n : ℕ}
    (U : SimplicialObject.Truncated C n) [U.HasSkeleton]
    (V : SimplicialObject C) :
    (U.skeleton ⟶ V) ≃
      (U ⟶ (SimplexCategory.Truncated.inclusion n).op ⋙ V) :=
  Functor.LeftKanExtension.homEquiv
    (SimplexCategory.Truncated.inclusion n).op U V

/-- The morphism of chosen objectwise skeletons induced by a truncated simplicial morphism. -/
@[stacks 018N "map between chosen objectwise skeletons"]
noncomputable abbrev map {C : Type u} [Category.{v} C] {n : ℕ}
    {U V : SimplicialObject.Truncated C n} [U.HasSkeleton] [V.HasSkeleton]
    (f : U ⟶ V) : U.skeleton ⟶ V.skeleton :=
  Functor.LeftKanExtension.map
    (SimplexCategory.Truncated.inclusion n).op f

end skeleton

/-- The coefficient category admits all `n`-coskeletons. -/
@[stacks 0183 "existence of coskeletons"]
abbrev HasCoskeletons (C : Type u) [Category.{v} C] (n : ℕ) : Prop :=
  ∀ F : (SimplexCategory.Truncated n)ᵒᵖ ⥤ C,
    CategoryTheory.SimplicialObject.Truncated.HasCoskeleton F

/-- The coefficient category admits all `n`-coskeletons as pointwise right Kan extensions. -/
@[stacks 0183 "pointwise construction of coskeletons"]
abbrev HasPointwiseCoskeletons (C : Type u) [Category.{v} C] (n : ℕ) : Prop :=
  ∀ F : (SimplexCategory.Truncated n)ᵒᵖ ⥤ C,
    CategoryTheory.SimplicialObject.Truncated.HasPointwiseCoskeleton F

/-- The coefficient category admits all `n`-skeletons. -/
@[stacks 018N "existence of skeletons"]
abbrev HasSkeletons (C : Type u) [Category.{v} C] (n : ℕ) : Prop :=
  ∀ F : (SimplexCategory.Truncated n)ᵒᵖ ⥤ C,
    CategoryTheory.SimplicialObject.Truncated.HasSkeleton F

/-- The coefficient category admits all `n`-skeletons as pointwise left Kan extensions. -/
@[stacks 018N "pointwise construction of skeletons"]
abbrev HasPointwiseSkeletons (C : Type u) [Category.{v} C] (n : ℕ) : Prop :=
  ∀ F : (SimplexCategory.Truncated n)ᵒᵖ ⥤ C,
    CategoryTheory.SimplicialObject.Truncated.HasPointwiseSkeleton F

end CategoryTheory.SimplicialObject.Truncated
