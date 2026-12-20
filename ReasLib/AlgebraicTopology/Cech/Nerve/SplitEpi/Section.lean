/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.Cech.Nerve.Projection
public import Mathlib.AlgebraicTopology.ExtraDegeneracy
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Sections of split Čech nerves

This module owns the functorial Čech-nerve section associated to a bundled split
epimorphism.  An explicit section and its identity enter this API through `SplitEpi.mk`.
-/

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]
variable {X Y : C} {f : X ⟶ Y}
variable [(Arrow.mk f).HasCechNerve]

namespace SplitEpi

namespace cechNerve

namespace sectionEndomorphism

end sectionEndomorphism

namespace sectionMap

/-- The degreewise diagonal section from the target of a split epimorphism to its Čech nerve. -/
@[stacks 019P "degreewise split Čech-nerve section"]
def app (S : SplitEpi f) (n : SimplexCategoryᵒᵖ) :
    Y ⟶ (Arrow.mk f).cechNerve.obj n :=
  Arrow.cechNerve.lift (Arrow.mk f) n (𝟙 Y)
    (fun _ : Fin (n.unop.len + 1) ↦ S.section_) (fun _ ↦ S.id)

end sectionMap

namespace augmentation

end augmentation

end cechNerve

end SplitEpi

end CategoryTheory
