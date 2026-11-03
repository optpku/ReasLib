/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.Tactic.CrossRefAttribute

/-!
# Characterizations of module torsion

This leaf records the elementwise formulations of torsion, torsion-freeness, and torsion modules
used throughout the Stacks Project.  The underlying data remain Mathlib's
`Submodule.torsion`, `Module.IsTorsionFree`, and `Module.IsTorsion`.

@stack 0536
-/

@[expose] public section

universe u v w

namespace Submodule

variable {R : Type u} {M : Type v}

/- Proof strategy: rewrite with `Submodule.mem_torsion_iff`, then identify
`R⁰` with the nonzero scalars using `mem_nonZeroDivisors_iff_ne_zero`. -/

/- Proof strategy: combine `Submodule.isTorsionFree_iff_torsion_eq_bot` with
`Submodule.eq_bot_iff`. -/

end Submodule

namespace Module

variable {R : Type u} {M : Type v}

/- Proof strategy: unfold `Module.IsTorsion` and rewrite each elementwise goal with
`Submodule.mem_torsion_iff`. -/

end Module
