/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.FiniteFree
public import ReasLib.Algebra.Homology.ChainComplex.TrivialSum
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite sums of trivial finite free complexes

This is the finite-free specialization of `ChainComplex.trivialSums`.  It
accepts arbitrary bundled finite-free modules, without choosing coordinates.
Coordinate models of disks belong in `FiniteFree.IdentityDisk`.
-/

@[expose] public section

open CategoryTheory ChainComplex

universe u

namespace FiniteFreeComplex

variable {R : Type u} [Ring R]

/-- A chain complex of `R`-modules is a trivial finite free sum if it lies in
the finite-coproduct-and-isomorphism closure of degree-zero singles and
identity disks on arbitrary finite-free modules. -/
@[stacks 00MY "trivial finite free sums"]
abbrev IsTrivialSum : ObjectProperty (ChainComplex (ModuleCat R) ℕ) :=
  ChainComplex.trivialSums (ModuleCat.finiteFree R)

namespace IsTrivialSum

end IsTrivialSum

end FiniteFreeComplex
