/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.AlternatingMinimization.Scheme
public import ReasLib.Optimization.Problems.AlternatingMinimization

/-!
# Composite alternating-minimization steps

The objective for a single block adds its penalty to the coupled term with
all other blocks frozen. Earlier blocks use their updated values and later
blocks use their values at the start of the sweep.
`IsAlternatingMinimizationCompositeStep` records the minimization of these
slices together with the standing composite model assumptions.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 14.
-/

@[expose] public section

universe u

noncomputable section

section

variable {p : ℕ} {Ei : Fin p → Type u}

/-- The composite one-block objective freezes earlier blocks at `xNext`, later blocks at `xk`,
and adds the active block penalty `g i`. -/
def alternating_minimization_composite_block_objective
    (f : ((i : Fin p) → Ei i) → EReal)
    (g : (i : Fin p) → Ei i → EReal)
    (xk xNext : (i : Fin p) → Ei i) (i : Fin p) : Ei i → EReal :=
  fun xi ↦
    f (alternating_minimization_partial_state xk xNext i xi) + g i xi

/-- Evaluating the composite one-block objective gives the mixed-state value of `f` plus the
active penalty term. -/
@[simp] theorem alternating_minimization_composite_block_objective_apply
    (f : ((i : Fin p) → Ei i) → EReal)
    (g : (i : Fin p) → Ei i → EReal)
    (xk xNext : (i : Fin p) → Ei i) (i : Fin p) (xi : Ei i) :
    alternating_minimization_composite_block_objective f g xk xNext i xi =
      f (alternating_minimization_partial_state xk xNext i xi) + g i xi := by
  rfl

variable [∀ i, NormedAddCommGroup (Ei i)]
variable [∀ i, NormedSpace ℝ (Ei i)]

/-- A composite alternating-minimization step extends the standing composite-model assumptions
with global minimization of every mixed one-block objective at the updated block. -/
class IsAlternatingMinimizationCompositeStep
    (f : ((i : Fin p) → Ei i) → EReal)
    (g : (i : Fin p) → Ei i → EReal)
    (xk xNext : (i : Fin p) → Ei i) : Prop
    extends IsAlternatingMinimizationCompositeModel f g where
  block_isMinOn (i : Fin p) :
    IsMinOn
      (alternating_minimization_composite_block_objective f g xk xNext i)
      Set.univ
      (xNext i)

namespace IsAlternatingMinimizationCompositeStep

variable {f : ((i : Fin p) → Ei i) → EReal}
variable {g : (i : Fin p) → Ei i → EReal}
variable {xk xNext : (i : Fin p) → Ei i}

/-- A composite alternating-minimization step carries its inherited composite-model assumptions. -/
theorem instIsAlternatingMinimizationCompositeModel
    (h : IsAlternatingMinimizationCompositeStep f g xk xNext) :
    IsAlternatingMinimizationCompositeModel f g :=
  h.toIsAlternatingMinimizationCompositeModel

end IsAlternatingMinimizationCompositeStep

end
