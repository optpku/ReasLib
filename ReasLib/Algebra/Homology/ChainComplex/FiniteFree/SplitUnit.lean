/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.ChainComplex.FiniteFree.Coordinates
public import ReasLib.Algebra.Homology.ChainComplex.FiniteFree.IdentityDisk

@[expose] public section

/-!
# Splitting a unit entry from a finite free complex

@stack 00MT

This leaf owns the decomposition theorem; coordinate changes, rank profiles,
and the coordinate identity disk remain in their finer-grained owner leaves.
-/

open CategoryTheory CategoryTheory.Limits ChainComplex

noncomputable section

universe u

namespace FiniteFreeComplex

end FiniteFreeComplex
