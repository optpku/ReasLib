/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-!
# Asymptotic equivalence from a scaled quotient

A nonzero quotient limit gives asymptotic equivalence to a scalar multiple of the denominator.
-/

public section

open Filter
open scoped Topology

namespace Asymptotics

/-- If `f / g` tends to a nonzero scalar `C` along `l`, then `f` is asymptotically
equivalent to `C * g` along `l`. -/
lemma isEquivalent_const_mul_of_div_tendsto {ι 𝕜 : Type*} [NormedField 𝕜]
    {l : Filter ι} {f g : ι → 𝕜} {C : 𝕜}
    (hC : C ≠ 0) (h : Tendsto (fun i ↦ f i / g i) l (𝓝 C)) :
    f ~[l] (fun i ↦ C * g i) := by
  apply isEquivalent_of_tendsto_one
  change Tendsto (fun i ↦ f i / (C * g i)) l (𝓝 1)
  simpa only [div_mul_eq_div_div_swap, div_self hC] using h.div_const C

end Asymptotics
