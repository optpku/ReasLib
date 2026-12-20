/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.TensorProduct
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleEmbedding
public import ReasLib.Algebra.Module.IdealPower.Submodule.Sequential
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived systems of ideal-power submodules

This leaf places the positive adic submodule system in degree zero.  It provides
the module-parametric system, its regular-module specialization `(I ^ (n + 1))[0]`,
and the fixed-right derived-tensor system used by adic comparison arguments.
@stack 0G3M
@stack 0G3N
-/

@[expose] public section

open CategoryTheory
open Opposite

noncomputable section

universe u v

namespace CategoryTheory.DerivedCategory.IdealPower.Submodule

variable {A : Type u} [CommRing A]

/- The zero-based index here denotes the positive exponent `n + 1`; keeping it in a nested
namespace prevents accidental mixing with `Ideal.PowerSubmodule.stage`, whose index starts at `I⁰`. -/
namespace Positive

/-- The positive adic stage `(I ^ (n + 1) M)[0]` in the derived category. -/
@[stacks 0G3M "positive adic submodule derived stage"]
abbrev stage
    (I : Ideal A) (M : ModuleCat.{v} A) (n : ℕ) :
    DerivedCategory (ModuleCat.{v} A) :=
  ModuleCat.single0 (Ideal.PowerSubmodule.positiveStageObj I M n)

/-- The derived successor transition
`(I ^ (n + 2) M)[0] ⟶ (I ^ (n + 1) M)[0]`. -/
@[stacks 0G3M "positive adic submodule derived transition"]
abbrev step
    (I : Ideal A) (M : ModuleCat.{v} A) (n : ℕ) :
    stage I M (n + 1) ⟶ stage I M n :=
  ModuleCat.single0Functor.map (Ideal.PowerSubmodule.positiveStep I M n)

/-- The positive adic submodule system placed in degree zero. -/
@[stacks 0G3M "positive adic submodule derived system"]
abbrev system
    (I : Ideal A) (M : ModuleCat.{v} A) :
    SequentialInverseSystem (DerivedCategory (ModuleCat.{v} A)) :=
  Functor.ofOpSequence (step I M)

/-- The `n`th regular-module stage `(I ^ (n + 1))[0]`. -/
@[stacks 0G3M "positive ideal-power derived stage"]
abbrev regularStage (I : Ideal A) (n : ℕ) :
    DerivedCategory (ModuleCat A) :=
  stage I (ModuleCat.of A A) n

/-- The successor transition `(I ^ (n + 2))[0] ⟶ (I ^ (n + 1))[0]`. -/
@[stacks 0G3M "positive ideal-power derived transition"]
abbrev regularStep (I : Ideal A) (n : ℕ) :
    regularStage I (n + 1) ⟶ regularStage I n :=
  step I (ModuleCat.of A A) n

/-- The positive regular ideal-power system `((I ^ (n + 1))[0])ₙ`. -/
@[stacks 0G3M "positive ideal-power derived system"]
abbrev regularSystem (I : Ideal A) :
    SequentialInverseSystem (DerivedCategory (ModuleCat A)) :=
  system I (ModuleCat.of A A)

end Positive

end CategoryTheory.DerivedCategory.IdealPower.Submodule
