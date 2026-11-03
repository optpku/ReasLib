/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.InSetsOver.TwoFibreProduct.Basic
public import ReasLib.CategoryTheory.Fibered.Stack.TwoFibreProduct.Discrete
import Mathlib.Tactic.CrossRefAttribute

/-!
# Set-source specialization of two-fibre-product closure

This leaf specializes the neutral groupoid-stack closure theorem to a setoid-stack cospan whose
two sources are bundled stacks in sets.  The reusable proof owner remains in
`StackOver.Groupoids.TwoFibreProduct`.
-/

@[expose] public section

universe u v w vB

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

namespace StackOver.Setoids.TwoFibreProduct

end StackOver.Setoids.TwoFibreProduct

end CategoryTheory
