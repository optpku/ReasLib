/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.KanExtension.Pointwise

/-!
# Kan extensions between truncation levels

This leaf owns chosen coskeletons and skeletons from one truncation level to a larger level,
together with their universal map APIs.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

noncomputable section

universe u v

namespace CategoryTheory.SimplicialObject.Truncated

namespace Between

/-- A truncated simplicial object admits its coskeleton up to a specified larger truncation
level. -/
@[stacks 018B "existence of an objectwise coskeleton between truncation levels"]
abbrev HasCoskeleton {C : Type u} [Category.{v} C] {n : ℕ}
    (U : SimplicialObject.Truncated C n) (m : ℕ) (h : n ≤ m) : Prop :=
  (SimplexCategory.Truncated.incl n m h).op.HasRightKanExtension U

/-- A truncated simplicial object admits its pointwise coskeleton up to a specified larger
truncation level. -/
@[stacks 018B "pointwise objectwise coskeleton between truncation levels"]
abbrev HasPointwiseCoskeleton {C : Type u} [Category.{v} C] {n : ℕ}
    (U : SimplicialObject.Truncated C n) (m : ℕ) (h : n ≤ m) : Prop :=
  (SimplexCategory.Truncated.incl n m h).op.HasPointwiseRightKanExtension U

/-- A truncated simplicial object admits its skeleton up to a specified larger truncation
level. -/
@[stacks 018N "existence of an objectwise skeleton between truncation levels"]
abbrev HasSkeleton {C : Type u} [Category.{v} C] {n : ℕ}
    (U : SimplicialObject.Truncated C n) (m : ℕ) (h : n ≤ m) : Prop :=
  (SimplexCategory.Truncated.incl n m h).op.HasLeftKanExtension U

/-- A truncated simplicial object admits its pointwise skeleton up to a specified larger
truncation level. -/
@[stacks 018N "pointwise objectwise skeleton between truncation levels"]
abbrev HasPointwiseSkeleton {C : Type u} [Category.{v} C] {n : ℕ}
    (U : SimplicialObject.Truncated C n) (m : ℕ) (h : n ≤ m) : Prop :=
  (SimplexCategory.Truncated.incl n m h).op.HasPointwiseLeftKanExtension U

/-- The chosen coskeleton of a truncated simplicial object up to a larger truncation level. -/
@[stacks 018B "chosen objectwise coskeleton between truncation levels"]
noncomputable def coskeleton {C : Type u} [Category.{v} C] {n : ℕ}
    (U : SimplicialObject.Truncated C n) (m : ℕ) (h : n ≤ m)
    [HasCoskeleton U m h] :
    SimplicialObject.Truncated C m :=
  (SimplexCategory.Truncated.incl n m h).op.rightKanExtension U

namespace coskeleton

/-- The counit of the chosen coskeleton between two truncation levels. -/
@[stacks 018B "counit of an objectwise coskeleton between truncation levels"]
noncomputable def counit {C : Type u} [Category.{v} C] {n : ℕ}
    (U : SimplicialObject.Truncated C n) (m : ℕ) (h : n ≤ m)
    [HasCoskeleton U m h] :
    (SimplexCategory.Truncated.incl n m h).op ⋙ Between.coskeleton U m h ⟶ U :=
  (SimplexCategory.Truncated.incl n m h).op.rightKanExtensionCounit U

/-- The lift to a chosen coskeleton between truncation levels. -/
@[stacks 018B "lift to an objectwise coskeleton between truncation levels"]
noncomputable def lift {C : Type u} [Category.{v} C] {n : ℕ}
    (U : SimplicialObject.Truncated C n) (m : ℕ) (h : n ≤ m)
    [HasCoskeleton U m h] (V : SimplicialObject.Truncated C m)
    (f : (SimplexCategory.Truncated.incl n m h).op ⋙ V ⟶ U) :
    V ⟶ Between.coskeleton U m h :=
  Functor.RightKanExtension.lift
    (SimplexCategory.Truncated.incl n m h).op U V f

/-- The universal Hom-equivalence of a chosen coskeleton between truncation levels. -/
@[stacks 018B "Hom equivalence for an objectwise coskeleton between truncation levels"]
noncomputable def homEquiv {C : Type u} [Category.{v} C] {n : ℕ}
    (U : SimplicialObject.Truncated C n) (m : ℕ) (h : n ≤ m)
    [HasCoskeleton U m h] (V : SimplicialObject.Truncated C m) :
    (V ⟶ Between.coskeleton U m h) ≃
      ((SimplexCategory.Truncated.incl n m h).op ⋙ V ⟶ U) :=
  Functor.RightKanExtension.homEquiv
    (SimplexCategory.Truncated.incl n m h).op U V

/-- A morphism of truncated simplicial objects induces a morphism of their chosen coskeletons
between the same truncation levels. -/
@[stacks 018B "map between objectwise coskeletons between truncation levels"]
noncomputable def map {C : Type u} [Category.{v} C] {n : ℕ}
    (m : ℕ) (h : n ≤ m) {U V : SimplicialObject.Truncated C n}
    [HasCoskeleton U m h] [HasCoskeleton V m h] (f : U ⟶ V) :
    Between.coskeleton U m h ⟶ Between.coskeleton V m h :=
  Functor.RightKanExtension.map
    (SimplexCategory.Truncated.incl n m h).op f

end coskeleton

/-- The chosen skeleton of a truncated simplicial object up to a larger truncation level. -/
@[stacks 018N "chosen objectwise skeleton between truncation levels"]
noncomputable def skeleton {C : Type u} [Category.{v} C] {n : ℕ}
    (U : SimplicialObject.Truncated C n) (m : ℕ) (h : n ≤ m)
    [HasSkeleton U m h] :
    SimplicialObject.Truncated C m :=
  (SimplexCategory.Truncated.incl n m h).op.leftKanExtension U

namespace skeleton

/-- The unit of the chosen skeleton between two truncation levels. -/
@[stacks 018N "unit of an objectwise skeleton between truncation levels"]
noncomputable def unit {C : Type u} [Category.{v} C] {n : ℕ}
    (U : SimplicialObject.Truncated C n) (m : ℕ) (h : n ≤ m)
    [HasSkeleton U m h] :
    U ⟶ (SimplexCategory.Truncated.incl n m h).op ⋙ Between.skeleton U m h :=
  (SimplexCategory.Truncated.incl n m h).op.leftKanExtensionUnit U

/-- The descent map from a chosen skeleton between truncation levels. -/
@[stacks 018N "descent from an objectwise skeleton between truncation levels"]
noncomputable def desc {C : Type u} [Category.{v} C] {n : ℕ}
    (U : SimplicialObject.Truncated C n) (m : ℕ) (h : n ≤ m)
    [HasSkeleton U m h] (V : SimplicialObject.Truncated C m)
    (f : U ⟶ (SimplexCategory.Truncated.incl n m h).op ⋙ V) :
    Between.skeleton U m h ⟶ V :=
  Functor.LeftKanExtension.desc
    (SimplexCategory.Truncated.incl n m h).op U V f

/-- The universal Hom-equivalence of a chosen skeleton between truncation levels. -/
@[stacks 018N "Hom equivalence for an objectwise skeleton between truncation levels"]
noncomputable def homEquiv {C : Type u} [Category.{v} C] {n : ℕ}
    (U : SimplicialObject.Truncated C n) (m : ℕ) (h : n ≤ m)
    [HasSkeleton U m h] (V : SimplicialObject.Truncated C m) :
    (Between.skeleton U m h ⟶ V) ≃
      (U ⟶ (SimplexCategory.Truncated.incl n m h).op ⋙ V) :=
  Functor.LeftKanExtension.homEquiv
    (SimplexCategory.Truncated.incl n m h).op U V

/-- A morphism of truncated simplicial objects induces a morphism of their chosen skeletons
between the same truncation levels. -/
@[stacks 018N "map between objectwise skeletons between truncation levels"]
noncomputable def map {C : Type u} [Category.{v} C] {n : ℕ}
    (m : ℕ) (h : n ≤ m) {U V : SimplicialObject.Truncated C n}
    [HasSkeleton U m h] [HasSkeleton V m h] (f : U ⟶ V) :
    Between.skeleton U m h ⟶ Between.skeleton V m h :=
  Functor.LeftKanExtension.map
    (SimplexCategory.Truncated.incl n m h).op f

end skeleton

/-- The coefficient category admits coskeletons from level `n` to level `m`. -/
@[stacks 018B "existence of coskeletons between truncation levels"]
abbrev HasCoskeletons (C : Type u) [Category.{v} C]
    (n m : ℕ) (h : n ≤ m) : Prop :=
  ∀ F : (SimplexCategory.Truncated n)ᵒᵖ ⥤ C,
    HasCoskeleton F m h

/-- The coefficient category admits pointwise coskeletons from level `n` to level `m`. -/
@[stacks 018B "pointwise coskeletons between truncation levels"]
abbrev HasPointwiseCoskeletons (C : Type u) [Category.{v} C]
    (n m : ℕ) (h : n ≤ m) : Prop :=
  ∀ F : (SimplexCategory.Truncated n)ᵒᵖ ⥤ C,
    HasPointwiseCoskeleton F m h

/-- The coefficient category admits skeletons from level `n` to level `m`. -/
@[stacks 018N "existence of skeletons between truncation levels"]
abbrev HasSkeletons (C : Type u) [Category.{v} C]
    (n m : ℕ) (h : n ≤ m) : Prop :=
  ∀ F : (SimplexCategory.Truncated n)ᵒᵖ ⥤ C,
    HasSkeleton F m h

/-- The coefficient category admits pointwise skeletons from level `n` to level `m`. -/
@[stacks 018N "pointwise skeletons between truncation levels"]
abbrev HasPointwiseSkeletons (C : Type u) [Category.{v} C]
    (n m : ℕ) (h : n ≤ m) : Prop :=
  ∀ F : (SimplexCategory.Truncated n)ᵒᵖ ⥤ C,
    HasPointwiseSkeleton F m h

end Between

end CategoryTheory.SimplicialObject.Truncated
