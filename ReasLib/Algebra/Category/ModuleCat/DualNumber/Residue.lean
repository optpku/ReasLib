/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.ModuleCat.DualNumber.Epsilon
public import ReasLib.RingTheory.DualNumber.Residue

@[expose] public section

/-!
# The residue module of the dual numbers

This file owns the module-level data used by periodic resolutions over the dual
numbers.  Homological constructions belong in downstream files.

@stack 0A5Q
@stack 0A5U
-/

noncomputable section

universe u

open CategoryTheory
open scoped DualNumber

namespace DualNumber

variable (k : Type u) [CommRing k]

/-- The residue module `k[ε] / (ε)` over the dual numbers. -/
@[stacks 0A5Q "the residue module of the dual numbers",
  stacks 0A5U "the residue module of the dual numbers"]
abbrev residueModule : ModuleCat k[ε] :=
  ModuleCat.of k[ε] (k[ε] ⧸ epsIdeal k)

/-- Multiplication by `ε` as an endomorphism of the regular dual-number module. -/
@[stacks 0A5Q "multiplication by epsilon", stacks 0A5U "multiplication by epsilon"]
def epsEnd :
    ModuleCat.of k[ε] k[ε] ⟶ ModuleCat.of k[ε] k[ε] :=
  ModuleCat.DualNumber.epsEnd (ModuleCat.of k[ε] k[ε])

/-- The quotient map from the regular dual-number module to its residue module. -/
@[stacks 0A5Q "dual-number residue quotient", stacks 0A5U "dual-number residue quotient"]
def residueQuotient :
    ModuleCat.of k[ε] k[ε] ⟶ residueModule k :=
  ModuleCat.ofHom
    (Ideal.Quotient.mkₐ k[ε] (epsIdeal k)).toLinearMap

end DualNumber
