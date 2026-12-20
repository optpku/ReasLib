/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Optimization.BregmanFDeriv
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Order.Filter.Extr

/-!
# Bregman proximal minimization

At a feasible base point `z`, the Bregman proximal objective adds the
dual pairing `g(x - z)` to the divergence from `z) to `x`. The map
`bregmanProx` selects a minimizer over the feasible set when one exists
and returns `z` otherwise.
-/

@[expose] public section

namespace Optimization

open ReasLib

/-- Choose a feasible minimizer of the dual pairing with x - z plus the Bregman divergence
from z to x. If the objective has no feasible minimizer, return the feasible base point z. -/
noncomputable def bregmanProx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Q : Set E) (d : E → ℝ) (z : Q)
    (g : Module.Dual ℝ E) : Q := by
  classical
  let Φ : E → ℝ := fun x => g (x - z) + bregmanDivergence d z x
  by_cases h : ∃ x : Q, IsMinOn Φ Q x
  · exact Classical.choose h
  · exact z

/-- If the minimization problem has a minimizer, `bregmanProx` selects one. -/
lemma bregmanProx_isMinOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Q : Set E} {d : E → ℝ} (z : Q) (g : Module.Dual ℝ E)
    (hmin :
      ∃ x : Q,
        IsMinOn (fun x : E => g (x - z) + bregmanDivergence d z x) Q x) :
    IsMinOn (fun x : E => g (x - z) + bregmanDivergence d z x) Q
      (bregmanProx Q d z g) := by
  classical
  let Φ : E → ℝ := fun x => g (x - z) + bregmanDivergence d z x
  change IsMinOn Φ Q
    (((if h : ∃ x : Q, IsMinOn Φ Q x then Classical.choose h else z) : Q) : E)
  rw [dite_eq_left hmin]
  exact Classical.choose_spec hmin

end Optimization
