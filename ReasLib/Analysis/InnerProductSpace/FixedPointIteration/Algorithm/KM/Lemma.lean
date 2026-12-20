/-
Copyright (c) 2025 Jian Yu, Yifan Bai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, fixed-point-iterations-in-lean, Jian Yu, Yifan Bai
Source: https://github.com/TTony2019/fixed-point-iterations-in-lean
-/
import Mathlib.Analysis.InnerProductSpace.ProdL2
import ReasLib.Analysis.InnerProductSpace.FixedPointIteration.Nonexpansive.Definitions
import ReasLib.Analysis.InnerProductSpace.FixedPointIteration.InnerProductSpace.Compact

import ReasLib.Analysis.InnerProductSpace.Fejer

/-!
# Weak convergence of Fejér-monotone sequences

A Fejér-monotone sequence converges weakly when all its weak subsequential limits
belong to the nonempty reference set.
-/

open Filter TopologicalSpace

set_option linter.unusedSectionVars false

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- In a separable real Hilbert space, a sequence that is Fejér monotone with respect
to a nonempty set `D` converges weakly to a point of `D` if every weak subsequential
limit belongs to `D`. -/
theorem WeakConv_of_Fejermonotone_of_clusterpt_in [SeparableSpace H] [CompleteSpace H]
    (D : Set H) (hD : D.Nonempty) (x : ℕ → H)
    (hx : IsFejerMonotoneWithRespectTo x D) (hw : ∀ p : H, WeakSubseqLimitPt p x → p ∈ D) :
  ∃ p0 ∈ D, WeakConverge x p0 := by
  simpa only [WeakConverge, Function.comp_def] using
    (IsFejerMonotoneWithRespectTo.exists_tendsto_weakly_of_cluster_mem hD x hx (by
      simpa only [WeakSubseqLimitPt, WeakConverge, HasSubsequenceTendstoTo, Function.comp_def]
        using hw))
