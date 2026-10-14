module

public import ReasLib.Analysis.Convex.Set

@[expose] public section

universe u

/- Definition 1.11: a subset of a real vector space is convex exactly when it contains every
combination `t • x + (1 - t) • y` of its points with `t ∈ [0,1]`. -/
#check (convex_iff_smul_add_sub_mem :
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] (C : Set E),
    Convex ℝ C ↔
      ∀ ⦃x y : E⦄, x ∈ C → y ∈ C → ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
        t • x + (1 - t) • y ∈ C)
