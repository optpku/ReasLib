/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Module.IdealPower.Submodule
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tensor multiplication into ideal-power submodules

This leaf owns the canonical multiplication map

`(I ^ n A) ⊗[A] M ⟶ I ^ n M`

and its functoriality in `M` and in the filtration exponent.  The construction is
independent of derived categories and can therefore be reused by ordinary module,
complex, and derived comparison APIs.
@stack 0G3N
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped TensorProduct

noncomputable section

universe u v w

namespace Ideal.PowerSubmodule

section Linear

variable {A : Type u} [CommSemiring A]
variable (I : Ideal A) (n : ℕ)
variable (M : Type v) [AddCommMonoid M] [Module A M]

end Linear

section Bundled

variable {A : Type u} [CommRing A]

/-- Tensoring the regular-module inclusion gives the transition between the corresponding
fixed-left tensor functors. -/
@[stacks 0G3N "tensor transition between ideal-power stages"]
def tensorInclusionNatTrans (I : Ideal A) {m n : ℕ} (h : m ≤ n) :
    tensorLeft (stageObj I (ModuleCat.of A A) n) ⟶
      tensorLeft (stageObj I (ModuleCat.of A A) m) :=
  (tensoringLeft (ModuleCat A)).map (inclusion I (ModuleCat.of A A) h)

end Bundled

end Ideal.PowerSubmodule
