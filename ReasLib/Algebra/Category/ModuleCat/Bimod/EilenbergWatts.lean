/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Adjunction.Basic
public import ReasLib.Algebra.Category.ModuleCat.Bimod.RelativeTensor.ModuleFunctor

/-!
# Imports for the Eilenberg–Watts theorem

This module re-exports relative tensor product machinery for bimodules and Mathlib's APIs for
adjunctions, exactness of functors, and lists of equivalent propositions. Relative tensoring
with an `(A, B)`-bimodule is the construction that takes right `A`-modules to right `B`-modules
in the Eilenberg–Watts theorem.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Module.Bimodule.RelativeTensor

namespace ModuleCat.EilenbergWatts

end ModuleCat.EilenbergWatts
