/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.WithTopFunction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Epigraph of a real power of absolute value

`Real.absRpowEpigraph` uses the constrained epigraph on the entire real line with
`WithTop ℝ` values. At a real point `x`, a real height `t` belongs to the epigraph
exactly when `t ≥ |x| ^ p`.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, second edition (2018), Chapter 5.
-/

@[expose] public section

/-- The epigraph on all of `ℝ` of the absolute real power `x ↦ |x| ^ p`, viewed as a
`WithTop ℝ`-valued function. -/
noncomputable abbrev Real.absRpowEpigraph (p : ℝ) : Set (ℝ × ℝ) :=
  constrainedEpigraph (Set.univ : Set ℝ)
    (fun x : ℝ ↦ ((|x| ^ p : ℝ) : WithTop ℝ))

/-- A point `(x, t)` belongs to the epigraph of `x ↦ |x| ^ p` on `ℝ` exactly when its
height `t` is at least `|x| ^ p`. -/
@[simp] theorem mem_constrainedEpigraph_abs_pow_iff {p x t : ℝ} :
    (x, t) ∈ constrainedEpigraph (Set.univ : Set ℝ)
      (fun y : ℝ ↦ ((|y| ^ p : ℝ) : WithTop ℝ)) ↔
      t ≥ |x| ^ p := by
  rw [mem_constrainedEpigraph_iff]
  constructor
  · rintro ⟨_, hxt⟩
    exact_mod_cast hxt
  · intro hxt
    refine ⟨by simp, ?_⟩
    exact_mod_cast hxt
