/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
public import ReasLib.Algebra.Homology.ChainComplex.DualNumber.Periodic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Projective dimension of the dual-number residue module

The periodic resolution of the residue module over the dual numbers consists of projective terms,
but the residue module has infinite projective dimension.

@stack 0A5Q
-/

@[expose] public section

open CategoryTheory

universe u

namespace DualNumber.Periodic

variable (k : Type u) [Field k]

end DualNumber.Periodic
