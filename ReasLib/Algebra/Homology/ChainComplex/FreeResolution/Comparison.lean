/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory
public import ReasLib.Algebra.Homology.ChainComplex.FreeResolution
import Mathlib.Tactic.CrossRefAttribute

/-!
# Comparison with free chain complexes

@stack 00LS

The source complex in these comparison statements is only required to be termwise free; it need
not itself resolve its augmentation target.
-/

@[expose] public section

open CategoryTheory
open ChainComplex

universe u v

namespace ChainComplex.IsTermwiseFree

variable {R : Type u} [Ring R]
variable {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable {F G : ChainComplex (ModuleCat R) ℕ}

end ChainComplex.IsTermwiseFree
