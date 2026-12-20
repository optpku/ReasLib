/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.TopExtension

/-!
# Extending real-valued convex functions by positive infinity

`extendRealByTop` retains the real values on a set and assigns `+∞` outside it.
For a real-valued function convex on a nonempty subset of `Fin n → ℝ`, this extension
is proper convex on the whole space. A point of the original set gives a finite point
of the epigraph, and the extension never takes the value `-∞`.
-/

public section

/-- Extend a real-valued function by positive infinity outside its domain. -/
@[expose] noncomputable def extendRealByTop
    {X : Type*} (C : Set X) (g : X → ℝ) : X → EReal := by
  classical
  exact fun x ↦ if x ∈ C then g x else ⊤

/-- A convex real-valued function on a nonempty domain has a proper convex top extension. -/
lemma properConvexFunctionOn_extendRealByTop
    {n : ℕ} {C : Set (Fin n → ℝ)} (hC_nonempty : C.Nonempty)
    {g : (Fin n → ℝ) → ℝ} (hg : ConvexOn ℝ C g) :
    ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ))
      (extendRealByTop C g) := by
  classical
  have hext_eq :
      extendRealByTop C g =
        fun x ↦ if x ∈ C then (g x : EReal) else ⊤ := by
    funext x
    simp [extendRealByTop]
  have hext_conv :
      ConvexFunctionOn (Set.univ : Set (Fin n → ℝ))
        (extendRealByTop C g) := by
    -- Convexity is exactly the standard `if-top` extension of a convex-on branch.
    rw [hext_eq]
    simpa using (convexFunctionOn_univ_if_top (C := C) (g := g) hg)
  refine ⟨hext_conv, ?_, ?_⟩
  · rcases hC_nonempty with ⟨x0, hx0C⟩
    -- A point of `C` provides a finite epigraph witness for the extended function.
    refine ⟨(x0, g x0), ?_⟩
    refine
      (mem_epigraph_univ_iff
        (f := extendRealByTop C g)).2 ?_
    rw [hext_eq]
    simp [hx0C]
  · intro x _hx
    rw [hext_eq]
    -- The indicator extension takes finite real values on `C` and `⊤` off `C`, never `⊥`.
    by_cases hxC : x ∈ C
    · simp [hxC]
    · simp [hxC]
