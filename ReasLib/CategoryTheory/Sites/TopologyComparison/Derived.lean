/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.TopologyComparison.Sheaf
public import ReasLib.CategoryTheory.Sites.Over.Derived
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Derived
public import ReasLib.CategoryTheory.Adjunction.HomotopyCategory
public import ReasLib.CategoryTheory.Adjunction.BaseChange
public import ReasLib.CategoryTheory.Adjunction.Derived.Bounded
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Homotopy
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Below.Basic
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Canonical
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Bounded.RightDerived
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Bounded.Restriction
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Bounded.Square
public import ReasLib.CategoryTheory.Functor.Derived.Exact.Cochain
public import ReasLib.CategoryTheory.Functor.Derived.Adjunction.Restriction
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Derived functors for a topology comparison

The identity-site comparison is exact on abelian sheaves, so its bounded-below derived inverse
image is owned by the exact-functor API.  Direct images are only additive in general and therefore
use the canonical bounded or unbounded total right-derived owners.  This separation keeps
resolution assumptions on the right-derived side instead of imposing them on an exact inverse
image.
-/

open CategoryTheory CategoryTheory.Limits
open ComplexShape

noncomputable section

universe u v w

namespace CategoryTheory.GrothendieckTopology.Derived

variable {C : Type u} [Category.{v} C]
variable {τ τ' : GrothendieckTopology C}

section

variable (hle : τ' ≤ τ) (X : C)
variable [HasSheafify (τ.over X) AddCommGrpCat.{max u v}]
variable [HasSheafify (τ'.over X) AddCommGrpCat.{max u v}]

/-- The quasi-isomorphism denominator on the homotopy category of abelian sheaves over a
localized site. -/
@[stacks 0EZF "topology-comparison derived denominator"]
abbrev qis (J : GrothendieckTopology C) (X : C) :
    MorphismProperty
      (HomotopyCategory (Sheaf (J.over X) AddCommGrpCat.{max u v}) (up ℤ)) :=
  HomotopyCategory.quasiIso (Sheaf (J.over X) AddCommGrpCat.{max u v}) (up ℤ)

/-- The homotopy localization functor for abelian sheaves over a localized site. -/
@[stacks 0EZF "topology-comparison homotopy localization"]
noncomputable abbrev qh (J : GrothendieckTopology C) (X : C) :
    HomotopyCategory (Sheaf (J.over X) AddCommGrpCat.{max u v}) (up ℤ) ⥤
      DerivedCategory (Sheaf (J.over X) AddCommGrpCat.{max u v}) :=
  DerivedCategory.Qh

section

variable {hle X}

end

/-! The `Plus` namespace is the canonical bounded-below interface. -/
namespace Plus

section Pullback

variable (hle : τ' ≤ τ) (X : C)
variable [HasSheafify (τ.over X) AddCommGrpCat.{max u v}]
variable [HasSheafify (τ'.over X) AddCommGrpCat.{max u v}]

end Pullback

section RightDerived

variable (hle : τ' ≤ τ) (X : C)
variable [HasSheafify (τ.over X) AddCommGrpCat.{max u v}]
variable [HasSheafify (τ'.over X) AddCommGrpCat.{max u v}]

end RightDerived

section Relocalization

variable (hle : τ' ≤ τ) {X Y : C} (f : X ⟶ Y)
variable [HasPullbacksAlong f]
variable [HasSheafify (τ.over X) AddCommGrpCat.{max u v}]
variable [HasSheafify (τ.over Y) AddCommGrpCat.{max u v}]
variable [HasSheafify (τ'.over X) AddCommGrpCat.{max u v}]
variable [HasSheafify (τ'.over Y) AddCommGrpCat.{max u v}]

section BaseChange

variable [∀ P : (Over X)ᵒᵖ ⥤ AddCommGrpCat.{max u v},
  (Over.map f).op.HasPointwiseRightKanExtension P]

section PushforwardComparison

end PushforwardComparison

end BaseChange

end Relocalization

section ExplicitPullbacks

variable (hle : τ' ≤ τ) {X Y : C} (f : X ⟶ Y)
variable (hp : HasPullbacksAlong f)
variable [HasSheafify (τ.over X) AddCommGrpCat.{max u v}]
variable [HasSheafify (τ.over Y) AddCommGrpCat.{max u v}]
variable [HasSheafify (τ'.over X) AddCommGrpCat.{max u v}]
variable [HasSheafify (τ'.over Y) AddCommGrpCat.{max u v}]
variable [∀ P : (Over X)ᵒᵖ ⥤ AddCommGrpCat.{max u v},
  (Over.map f).op.HasPointwiseRightKanExtension P]

section PushforwardComparison

end PushforwardComparison

end ExplicitPullbacks

end Plus

end

end CategoryTheory.GrothendieckTopology.Derived
