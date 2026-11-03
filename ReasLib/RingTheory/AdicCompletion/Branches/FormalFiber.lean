/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.AdicCompletion.Branches
public import ReasLib.RingTheory.Normal.Nagata.GeometricallyNormalFormalFiber
import Mathlib.Tactic.CrossRefAttribute

/-!
# Branch numbers and geometrically normal formal fibers

For a Noetherian local ring with geometrically normal formal fibers, ordinary and geometric branch
numbers are preserved by maximal-ideal completion.

@stack 0C2E
-/

@[expose] public section

noncomputable section

open IsLocalRing

universe u v w

namespace BranchNumber

-- Proof strategy: geometric normality makes the radical of every extended henselization
-- minimal prime prime; apply
-- `branchNumber_eq_minimalPrimes_iff_radical_map_isPrime` to the canonical comparison.

end BranchNumber

namespace GeometricBranchNumber

-- Proof strategy: apply the ordinary branch equality to the strict henselizations; geometric
-- normality of formal fibers is preserved by the required residue-field base changes.

end GeometricBranchNumber
