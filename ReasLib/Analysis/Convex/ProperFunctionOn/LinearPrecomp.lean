/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.LinearImage

/-!
# Proper convexity under linear precomposition

Precomposing a proper convex extended-real function on a real coordinate space
with a linear map preserves proper convexity if the image meets the effective
domain. In the reverse direction, proper convexity of the composite implies
proper convexity of the original function when the map is surjective.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Sections 26 and 30.
-/

@[expose] public section

/-- Proper convexity of a surjective linear precomposition on the whole space implies proper
convexity of the original function. -/
lemma properConvexFunctionOn_of_precomp_linearMap_surjective
    {n m : ℕ}
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (hA : Function.Surjective A)
    {f : (Fin m → ℝ) → EReal}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fun x ↦ f (A x))) :
    ProperConvexFunctionOn (Set.univ : Set (Fin m → ℝ)) f := by
  refine ⟨?_, ?_, ?_⟩
  · -- Pull convexity back along the chosen preimages of `A`.
    refine (convexFunctionOn_iff_segment_inequality (C := Set.univ) (f := f)
      (hC := convex_univ) (hnotbot := ?_)).2 ?_
    · intro y hy
      rcases hA y with ⟨x, rfl⟩
      exact hf.2.2 x (by simp)
    · intro y hy z hz t ht0 ht1
      rcases hA y with ⟨x, rfl⟩
      rcases hA z with ⟨w, rfl⟩
      have hseg :=
        (convexFunctionOn_iff_segment_inequality
          (C := Set.univ) (f := fun x ↦ f (A x)) (hC := convex_univ) (hnotbot := hf.2.2)).1
          hf.1 x (by simp) w (by simp) t ht0 ht1
      simpa [map_sub, map_add, smul_add, add_comm, add_left_comm, add_assoc] using hseg
  · rcases hf.2.1 with ⟨⟨x, μ⟩, hxμ⟩
    refine ⟨(A x, μ), ?_⟩
    exact (mem_epigraph_univ_iff (f := f)).2 ((mem_epigraph_univ_iff (f := fun x ↦ f (A x))).1 hxμ)
  · intro y hy
    rcases hA y with ⟨x, rfl⟩
    exact hf.2.2 x (by simp)

/-- A linear pullback of a proper convex function is proper convex if some image point
belongs to the effective domain. -/
lemma properConvexFunctionOn_precomp_linearMap_of_mem_effectiveDomain {n m : ℕ}
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) {f : (Fin m → ℝ) → EReal}
    (hf : ProperConvexFunctionOn Set.univ f) {x : Fin n → ℝ}
    (hx : A x ∈ effectiveDomain Set.univ f) :
    ProperConvexFunctionOn Set.univ (fun z => f (A z)) := by
  refine ⟨convexFunctionOn_precomp_linearMap A f hf.1, ?_, fun z _ => hf.2.2 (A z) (by simp)⟩
  refine ⟨(x, (f (A x)).toReal), (mem_epigraph_univ_iff (f := fun z => f (A z))).2 ?_⟩
  change f (A x) ≤ ((f (A x)).toReal : EReal)
  rw [EReal.coe_toReal (mem_effectiveDomain_imp_ne_top hx) (hf.2.2 (A x) (by simp))]
