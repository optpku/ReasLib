/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Bicategory.Equivalence.Calculus.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Composition of bicategorical equivalences

This leaf owns the canonical unit, counit, and adjoint-equivalence structure
for a composite of bicategorical equivalences.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Bicategory
open scoped Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

namespace Bicategory.Equivalence

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

variable {x y z : B}

/-- The canonical unit of a composite bicategorical equivalence. -/
@[stacks 0040 "unit of a composite bicategorical equivalence"]
def trans.unitIso (e : x ≌ y) (f : y ≌ z) :
    𝟙 x ≅ (e.hom ≫ f.hom) ≫ (f.inv ≫ e.inv) :=
  e.unit ≪⊗≫
    whiskerRightIso (whiskerLeftIso e.hom f.unit) e.inv ≪⊗≫
      Iso.refl _

/-- The canonical counit of a composite bicategorical equivalence. -/
@[stacks 0040 "counit of a composite bicategorical equivalence"]
def trans.counitIso (e : x ≌ y) (f : y ≌ z) :
    (f.inv ≫ e.inv) ≫ (e.hom ≫ f.hom) ≅ 𝟙 z :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (whiskerLeftIso f.inv e.counit) f.hom ≪⊗≫
      f.counit

end Bicategory.Equivalence

end CategoryTheory
