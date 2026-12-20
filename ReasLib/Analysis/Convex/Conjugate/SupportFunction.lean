/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.SupportFunction
public import ReasLib.Analysis.Convex.Conjugate
public import ReasLib.Analysis.Convex.ExtendedIndicator
public import ReasLib.Analysis.Convex.Separation

/-!
# Conjugates of support functions

In a finite-dimensional real inner product space, the Fenchel conjugate of a
set's support function is the extended indicator of its closed convex hull.
The conjugate is zero on that hull. Strict separation supplies a direction
along which the conjugate payoff is unbounded above at each point outside the
hull.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 4.
-/

universe u

open InnerProductSpace (toDualMap)

@[expose] public section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- If every pairing `⟪u, k⟫` with `k ∈ K` is bounded above by `α`, then the support function of `K` at `u` is at most `α`. -/
lemma supportFunctionPrimal_le_of_forall_inner_le
    (K : Set E) (u : E) (α : ℝ) (hK : ∀ k ∈ K, inner ℝ u k ≤ α) :
    SupportFunction.support_function_primal K u ≤ (α : EReal) := by
  -- Rewrite the support function as a supremum and bound each element of the image.
  rw [SupportFunction.support_function_eq_sSup]
  refine sSup_le ?_
  rintro _ ⟨k, hk, rfl⟩
  have hk' : (((inner ℝ u k : ℝ) : EReal)) ≤ (α : EReal) := by
    exact_mod_cast hK k hk
  exact hk'

/-- For a point `y ∈ K`, the Fenchel conjugate of the primal support function of `K` is zero. -/
lemma conjugateSupportFunction_eq_zero_of_mem
    (K : Set E) {y : E} (hy : y ∈ K) :
    (conjugate_function_primal (SupportFunction.support_function_primal K)) y = 0 := by
  -- Expand the conjugate and show each term in the defining supremum is at most `0`.
  rw [conjugate_function_primal_apply, conjugate_function_apply]
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨z, rfl⟩
    have hz_le : (((toDualMap ℝ E y) z : ℝ) : EReal) ≤ SupportFunction.support_function_primal K z := by
      simpa [SupportFunction.support_function_primal_apply, InnerProductSpace.toDualMap_apply_apply,
        real_inner_comm]
        using SupportFunction.le_support_function_of_mem hy (toDualMap ℝ E z)
    exact (show ((((toDualMap ℝ E y) z : ℝ) : EReal) - SupportFunction.support_function_primal K z) ≤ 0 from
      EReal.sub_nonpos.mpr hz_le)
  · -- Evaluating the defining supremum at `z = 0` gives the reverse inequality.
    have hσzero_le : SupportFunction.support_function_primal K (0 : E) ≤ (0 : EReal) :=
      supportFunctionPrimal_le_of_forall_inner_le K 0 0 (by
        intro k hk
        simp)
    have hσzero_ge : (0 : EReal) ≤ SupportFunction.support_function_primal K (0 : E) := by
      simpa [SupportFunction.support_function_primal_apply, InnerProductSpace.toDualMap_apply_apply] using
        SupportFunction.le_support_function_of_mem hy (toDualMap ℝ E (0 : E))
    have hσzero : SupportFunction.support_function_primal K (0 : E) = 0 :=
      le_antisymm hσzero_le hσzero_ge
    refine le_sSup ?_
    refine Set.mem_range.mpr ⟨(0 : E), ?_⟩
    rw [hσzero]
    simp [InnerProductSpace.toDualMap_apply_apply]

/-- Outside a closed convex set `K`, the Fenchel conjugate of its primal support function is `⊤`. -/
lemma conjugateSupportFunction_eq_top_of_not_mem
    (K : Set E) (hK_closed : IsClosed K) (hK_convex : Convex ℝ K) {y : E} (hy : y ∉ K) :
    (conjugate_function_primal (SupportFunction.support_function_primal K)) y = ⊤ := by
  rcases Set.eq_empty_or_nonempty K with hK_empty | hK_nonempty
  · -- If `K` is empty, then the support function is `⊥`, so every conjugate integrand is `⊤`.
    rw [hK_empty, conjugate_function_primal_apply, conjugate_function_apply]
    refine (sSup_eq_top).2 ?_
    intro b hb
    refine ⟨⊤, Set.mem_range.mpr ⟨(0 : E), ?_⟩, hb⟩
    simp [SupportFunction.support_function_apply]
  · -- Otherwise, strict separation supplies a direction along which the conjugate grows to `⊤`.
    obtain ⟨p, hp_ne_zero, α, hpy, hpK⟩ :=
      strict_separation_closed_convex_point hK_nonempty hK_closed hK_convex hy
    rcases (InnerProductSpace.toDual ℝ E).surjective p with ⟨u, hu⟩
    have hu_apply (x : E) : p x = inner ℝ u x := by
      simpa [InnerProductSpace.toDual_apply_apply] using
        (congrArg (fun ψ : StrongDual ℝ E ↦ ψ x) hu).symm
    have hK_bound : ∀ k ∈ K, inner ℝ u k ≤ α := by
      intro k hk
      simpa [hu_apply k] using hpK k hk
    have hgap : 0 < inner ℝ y u - α := by
      have hpy' : inner ℝ y u > α := by
        simpa [hu_apply y, real_inner_comm] using hpy
      linarith
    rw [conjugate_function_primal_apply, conjugate_function_apply]
    refine (sSup_eq_top).2 ?_
    intro b hb
    rcases EReal.lt_iff_exists_real_btwn.1 hb with ⟨r, hbr, _⟩
    let δ : ℝ := inner ℝ y u - α
    have hδ : 0 < δ := by
      simpa [δ] using hgap
    obtain ⟨n, hn⟩ := exists_nat_gt (r / δ)
    have hr_lt_scaled : r < (n : ℝ) * δ := by
      have hn' : r / δ < (n : ℝ) := by
        exact_mod_cast hn
      exact (_root_.div_lt_iff₀ hδ).1 hn'
    have hsupport_scaled :
        SupportFunction.support_function_primal K ((n : ℝ) • u) ≤ ((((n : ℝ) * α : ℝ)) : EReal) := by
      refine supportFunctionPrimal_le_of_forall_inner_le K ((n : ℝ) • u) ((n : ℝ) * α) ?_
      intro k hk
      have hn_nonneg : 0 ≤ (n : ℝ) := by
        exact_mod_cast Nat.zero_le n
      simpa [real_inner_smul_left] using mul_le_mul_of_nonneg_left (hK_bound k hk) hn_nonneg
    have hpair_scaled :
        (((toDualMap ℝ E y) ((n : ℝ) • u) : ℝ) : EReal) =
          ((((n : ℝ) * inner ℝ y u : ℝ)) : EReal) := by
      rw [InnerProductSpace.toDualMap_apply_apply, real_inner_smul_right]
    have hlower :
        ((((n : ℝ) * δ : ℝ)) : EReal) ≤
          (((toDualMap ℝ E y) ((n : ℝ) • u) : ℝ) : EReal) - SupportFunction.support_function_primal K ((n : ℝ) • u) := by
      calc
        ((((n : ℝ) * δ : ℝ)) : EReal)
            = ((((n : ℝ) * inner ℝ y u : ℝ)) : EReal) -
                ((((n : ℝ) * α : ℝ)) : EReal) := by
                  rw [show (n : ℝ) * δ = (n : ℝ) * inner ℝ y u - (n : ℝ) * α by
                    simp [δ, mul_sub]]
                  rw [EReal.coe_sub]
        _ ≤ ((((n : ℝ) * inner ℝ y u : ℝ)) : EReal) - SupportFunction.support_function_primal K ((n : ℝ) • u) := by
              exact EReal.sub_le_sub le_rfl hsupport_scaled
        _ = (((toDualMap ℝ E y) ((n : ℝ) • u) : ℝ) : EReal) - SupportFunction.support_function_primal K ((n : ℝ) • u) := by
              rw [hpair_scaled]
    refine ⟨_, Set.mem_range.mpr ⟨(n : ℝ) • u, rfl⟩, ?_⟩
    calc
      b < (r : EReal) := hbr
      _ < ((((n : ℝ) * δ : ℝ)) : EReal) := by
            exact_mod_cast hr_lt_scaled
      _ ≤ (((toDualMap ℝ E y) ((n : ℝ) • u) : ℝ) : EReal) - SupportFunction.support_function_primal K ((n : ℝ) • u) := hlower

/-- The Fenchel conjugate of the primal support function of a set equals the extended indicator of its closed convex hull. -/
theorem conjugate_eq_extendedIndicator_closureConvexHull
    (C : Set E) :
    (conjugate_function_primal (SupportFunction.support_function_primal C)) = δ_ (closure (convexHull ℝ C)) := by
  let K : Set E := closure (convexHull ℝ C)
  have hσ : SupportFunction.support_function_primal C = SupportFunction.support_function_primal K := by
    simpa [K] using
      (SupportFunction.support_function_eq_support_function_convexHull C).trans
        (SupportFunction.support_function_eq_support_function_closure (convexHull ℝ C))
  have hconj : (conjugate_function_primal (SupportFunction.support_function_primal C)) = (conjugate_function_primal (SupportFunction.support_function_primal K)) :=
    congrArg conjugate_function_primal hσ
  have hK_closed : IsClosed K := by
    simpa [K] using isClosed_closure
  have hK_convex : Convex ℝ K := by
    simpa [K] using (convex_convexHull ℝ C).closure
  ext y
  have hpoint : (conjugate_function_primal (SupportFunction.support_function_primal C)) y = (conjugate_function_primal (SupportFunction.support_function_primal K)) y := by
    simpa using congrArg (fun f : E → EReal ↦ f y) hconj
  by_cases hy : y ∈ K
  · -- On `K`, the conjugate branch equals `0`, exactly like the indicator.
    calc
      (conjugate_function_primal (SupportFunction.support_function_primal C)) y = (conjugate_function_primal (SupportFunction.support_function_primal K)) y := hpoint
      _ = 0 := conjugateSupportFunction_eq_zero_of_mem K hy
      _ = (δ_ K) y := by simpa using (extendedIndicator_of_mem hy).symm
  · -- Outside `K`, strict separation forces the conjugate branch to be `⊤`.
    calc
      (conjugate_function_primal (SupportFunction.support_function_primal C)) y = (conjugate_function_primal (SupportFunction.support_function_primal K)) y := hpoint
      _ = ⊤ := conjugateSupportFunction_eq_top_of_not_mem K hK_closed hK_convex hy
      _ = (δ_ K) y := by simpa using (extendedIndicator_of_not_mem hy).symm

/-- Pointwise evaluation of the conjugate of a primal support function as an extended indicator. -/
@[simp] theorem conjugate_apply_eq_extendedIndicator_closureConvexHull
    (C : Set E) (x : E) :
    (conjugate_function_primal (SupportFunction.support_function_primal C)) x = (δ_ (closure (convexHull ℝ C))) x := by
  simpa using
    congrFun (conjugate_eq_extendedIndicator_closureConvexHull C) x


end
