module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Convex sets in real vector spaces

Characterizations of convexity for subsets of real vector spaces.
-/

universe u

/-- A subset of a real vector space is convex exactly when it contains every combination
`t • x + (1 - t) • y` of its points with `t ∈ [0, 1]`. -/
public theorem convex_iff_smul_add_sub_mem {E : Type u} [AddCommGroup E] [Module ℝ E] (C : Set E) :
    Convex ℝ C ↔
      ∀ ⦃x y : E⦄, x ∈ C → y ∈ C → ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
        t • x + (1 - t) • y ∈ C := by
  constructor
  · intro h
    exact fun {x} {y} hx hy {t} ht ↦
      (convex_iff_add_mem.1 h) hx hy ht.1 (sub_nonneg.2 ht.2) (by ring)
  · intro h
    refine convex_iff_add_mem.2 ?_
    intro x hx y hy a b ha hb hab
    have ha1 : a ≤ (1 : ℝ) := by linarith
    have hb' : b = 1 - a := by linarith
    simpa [hb'] using h hx hy ⟨ha, ha1⟩
