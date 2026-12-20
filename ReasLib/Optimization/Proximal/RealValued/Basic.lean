/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Proximal.Basic
public import ReasLib.Data.EReal.Function
public import ReasLib.Optimization.Proximal.Defs

/-!
# Proximal minimizers of real-valued functions

For a real-valued function on a normed additive group, coercing the function
to `EReal` gives the same proximal minimizers as minimizing the real
objective `v ↦ f v + ‖v - x‖ ^ 2 / 2`. The equivalence lets real-valued
arguments use the extended-real proximal correspondence.
-/

@[expose] public section

section
open Set

/- The existing extended-real proximal mapping agrees with the real-valued minimization relation. -/
theorem mem_prox_toEReal_iff {E : Type*} [NormedAddCommGroup E]
    (f : E → ℝ) (x u : E) :
    u ∈ prox[f.toEReal] x ↔ IsMinOn (fun v => f v+‖v-x‖^2/2) univ u := by
  simp only [mem_proximal_mapping_iff,isMinOn_iff,proximal_objective,Function.toEReal,Function.comp_apply,one_mul,
    ← EReal.coe_add,EReal.coe_le_coe_iff,div_eq_mul_inv,mul_comm]
