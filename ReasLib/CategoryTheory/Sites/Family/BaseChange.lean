/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.ChosenPullback
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Sites.Family

/-!
# Base change of fixed-target families

A fixed-target family pulls back componentwise along any morphism into its target. The resulting
family comes with its canonical projection back to the original family. This construction is
independent of covering or effective-epimorphism assumptions.

## Main declarations

* `SemiRepresentableFamily.Over.baseChange` - componentwise base change.
* `SemiRepresentableFamily.Over.baseChangeTo` - the canonical projection to the original family.
* `SemiRepresentableFamily.Over.baseChange_toPresieve` - the underlying presieve formula.
* `SemiRepresentableFamily.Over.baseChange_toSieve` - the generated-sieve formula.
-/

@[expose] public section

noncomputable section

universe w u v

namespace CategoryTheory

open Limits

namespace SemiRepresentableFamily.Over

variable {C : Type u} [Category.{v} C] {U V : C}

/-- The componentwise base change of a fixed-target family along `f : V ⟶ U`. -/
@[stacks 02ZD "componentwise family base change"]
noncomputable abbrev baseChange (K : Over.{w} U) (f : V ⟶ U)
    [∀ i : K.index, HasPullback (K.obj i).hom f] : Over.{w} V :=
  ofArrows
    (fun i : K.index ↦ pullback (K.obj i).hom f)
    (fun i ↦ pullback.snd (K.obj i).hom f)

end SemiRepresentableFamily.Over

end CategoryTheory
