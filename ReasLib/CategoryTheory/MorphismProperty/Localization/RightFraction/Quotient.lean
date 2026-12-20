/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.MorphismProperty.Localization.RightFraction

/-!
# The right-fraction quotient localization

This module gives the right-oriented quotient model associated to a right calculus of fractions.
Its Hom quotient is directly formed from `RightFractionRel`; composition is implemented through
mathlib's left-fraction quotient for `W.op`, while the public API stays entirely right-oriented.
-/

@[expose] public section

universe v u

namespace CategoryTheory.MorphismProperty.RightFraction

variable {C : Type u} [Category.{v} C]

/-- The category whose objects are those of `C` and whose morphisms are right-fraction classes.

The quotient representation is directly right-oriented. Its composition operation is transported
through mathlib's left-fraction construction on the opposite category. -/
@[nolint unusedArguments]
def Localization (_ : MorphismProperty C) := C

/-- The explicit composite of two right fractions after choosing a common source square.

The compatibility equation says that the numerator of the first fraction and the denominator of
the second fraction agree after the two comparison maps. -/
@[simp]
def comp₀ {W : MorphismProperty C} {X Y Z : C}
    [W.HasRightCalculusOfFractions]
    (z₁ : W.RightFraction X Y) (z₂ : W.RightFraction Y Z)
    (z₃ : W.RightFraction z₁.X' z₂.X') : W.RightFraction X Z :=
  RightFraction.mk (z₃.s ≫ z₁.s) (W.comp_mem _ _ z₃.hs z₁.hs) (z₃.f ≫ z₂.f)

namespace Localization

variable {W : MorphismProperty C} {X Y Z : C}

/-- Morphisms of the right-fraction quotient localization, represented by classes of right
fractions from `X` to `Y`. -/
def Hom (W : MorphismProperty C) (X Y : C) : Type (max u v) :=
  Quot (RightFractionRel : W.RightFraction X Y → W.RightFraction X Y → Prop)

namespace Hom

/-- The right-fraction quotient class represented by a concrete right fraction. -/
def mk (z : W.RightFraction X Y) : Localization.Hom W X Y :=
  Quot.mk _ z

/-- Composition of right-fraction quotient morphisms.

The arguments occur in categorical order: `z₁ : X ⟶ Y` is followed by `z₂ : Y ⟶ Z`.
The implementation reverses their order only internally when using the left-fraction quotient of
`W.op`. -/
@[stacks 04VH "composition on equivalence classes of right fractions"]
noncomputable def comp [W.HasRightCalculusOfFractions]
    (z₁ : Localization.Hom W X Y) (z₂ : Localization.Hom W Y Z) :
    Localization.Hom W X Z :=
  Quot.map
    (fun f : W.op.LeftFraction (Opposite.op Z) (Opposite.op X) ↦ f.unop)
    (fun _ _ h ↦ h.unop)
    (LeftFraction.Localization.Hom.comp
      (Quot.map (fun f : W.RightFraction Y Z ↦ f.op) (fun _ _ h ↦ h.op) z₂)
      (Quot.map (fun f : W.RightFraction X Y ↦ f.op) (fun _ _ h ↦ h.op) z₁))

end Hom

/-- The quotient class of the composite of two explicit right fractions.

The auxiliary right fraction is the canonical right-fraction replacement of the left fraction
with numerator `z₁.f` and denominator `z₂.s`. Consumers should use `comp_eq` when they have a
more convenient explicit common-source square. -/
noncomputable def _root_.CategoryTheory.MorphismProperty.RightFraction.comp
    [W.HasRightCalculusOfFractions]
    (z₁ : W.RightFraction X Y) (z₂ : W.RightFraction Y Z) :
    RightFraction.Localization.Hom W X Z :=
  Hom.mk (RightFraction.comp₀ z₁ z₂
    (LeftFraction.rightFraction (LeftFraction.mk z₁.f z₂.s z₂.hs)))

end Localization

end CategoryTheory.MorphismProperty.RightFraction
