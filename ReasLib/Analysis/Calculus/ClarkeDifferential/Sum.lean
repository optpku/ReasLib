/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.ClarkeDifferential
import ReasLib.Analysis.LocallyConvex.WeakDual
public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
public import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith

/-!
# The finite sum rule for Clarke differentials

For a finite family of real-valued functions locally Lipschitz at a common
point, the Clarke differential of their sum is contained in the Minkowski
sum of their Clarke differentials. The proof uses the subadditivity of the
Clarke directional derivative and the compactness of the set sum in the
weak-* topology.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*,
  Section 14.1.
-/

public section

noncomputable section

open scoped BigOperators ClarkeDifferential ClarkeDirectionalDerivative Pointwise Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For functions locally Lipschitz at `x`, the support value of the Minkowski sum of their
weak-* Clarke differentials at `x` is attained by summing the individual support maximizers. -/
private lemma exists_mem_toWeakDual_image_finsetSum_clarkeDifferential_eval_eq
    {ι : Type*} (s : Finset ι) (f : ι → E → ℝ) (x d : E)
    (h_local : ∀ i ∈ s, LocallyLipschitzAt (f i) x) :
    ∃ η ∈ s.sum (fun i ↦ StrongDual.toWeakDual '' (∂ᶜ (f i)) x),
      η d = s.sum (fun i ↦ clarkeDirectionalDerivReal (f i) x d) := by
  classical
  have hmax :
      ∀ i : s,
        ∃ ξ : StrongDual ℝ E, ξ ∈ (∂ᶜ (f i.1)) x ∧ ξ d = clarkeDirectionalDerivReal (f i.1) x d := by
    intro i
    have hgreat :=
      isGreatest_eval_clarkeDifferential
        (f i.1) x d (h_local i.1 i.2)
    rcases hgreat.1 with ⟨ξ, hξ, hξeval⟩
    exact ⟨ξ, hξ, hξeval⟩
  choose ξ hξmem hξeval using hmax
  let ζ : ι → StrongDual ℝ E := fun i ↦ if hi : i ∈ s then ξ ⟨i, hi⟩ else 0
  have hζmem : ∀ i ∈ s, ζ i ∈ (∂ᶜ (f i)) x := by
    intro i hi
    simpa [ζ, hi] using hξmem ⟨i, hi⟩
  have hζeval : ∀ i ∈ s, ζ i d = clarkeDirectionalDerivReal (f i) x d := by
    intro i hi
    simpa [ζ, hi] using hξeval ⟨i, hi⟩
  refine ⟨∑ i ∈ s, StrongDual.toWeakDual (ζ i), ?_, ?_⟩
  · -- Build the weak-dual witness termwise inside the finite Minkowski sum.
    exact Set.finsetSum_mem_finsetSum s
      (fun i ↦ StrongDual.toWeakDual '' (∂ᶜ (f i)) x)
      (fun i ↦ StrongDual.toWeakDual (ζ i))
      (fun i hi ↦ ⟨ζ i, hζmem i hi, rfl⟩)
  · -- Evaluation commutes with the finite sum and records the maximizing support values.
    let ev : WeakDual ℝ E →ₗ[ℝ] ℝ :=
      { toFun := fun η ↦ η d
        map_add' := by intro η₁ η₂; rfl
        map_smul' := by intro a η; rfl }
    calc
      (∑ i ∈ s, StrongDual.toWeakDual (ζ i)) d = ∑ i ∈ s, (StrongDual.toWeakDual (ζ i)) d := by
        change ev (∑ i ∈ s, StrongDual.toWeakDual (ζ i)) =
          ∑ i ∈ s, ev (StrongDual.toWeakDual (ζ i))
        rw [map_sum]
      _ = ∑ i ∈ s, clarkeDirectionalDerivReal (f i) x d := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        simpa using hζeval i hi

/-- If each `f i` in a finite family indexed by `s` is Lipschitz
near `x`, then the Clarke differential of the finite sum is contained in the pointwise sum of the
Clarke differentials of the summands. -/
theorem clarkeDifferential_finsetSum_subset
    {ι : Type*} (s : Finset ι) (f : ι → E → ℝ) (x : E)
    (h_local : ∀ i ∈ s, LocallyLipschitzAt (f i) x) :
    (∂ᶜ (fun y ↦ s.sum fun i ↦ f i y)) x ⊆
      s.sum (fun i ↦ (∂ᶜ (f i)) x) := by
  classical
  intro ξ hξ
  let S : Set (WeakDual ℝ E) := s.sum (fun i ↦ StrongDual.toWeakDual '' (∂ᶜ (f i)) x)
  have hsum_local : LocallyLipschitzAt (fun y ↦ s.sum fun i ↦ f i y) x :=
    locallyLipschitzAt_finsetSum s f x h_local
  have h_conv_sum :
      ∀ t : Finset ι, t ⊆ s →
        Convex ℝ (t.sum (fun i ↦ StrongDual.toWeakDual '' (∂ᶜ (f i)) x)) := by
    intro t hts
    induction t using Finset.induction_on with
    | empty =>
        simpa using (convex_zero : Convex ℝ (0 : Set (WeakDual ℝ E)))
    | @insert i t hi ht =>
        have his : i ∈ s := hts (by simp)
        have htts : t ⊆ s := by
          intro j hj
          exact hts (by simp [hj])
        have hi_conv :
            Convex ℝ (StrongDual.toWeakDual '' (∂ᶜ (f i)) x) := by
          simpa using
            (convex_clarkeDifferential_of_locallyLipschitzAt (f i) x (h_local i his)).linear_image
              (StrongDual.toWeakDual.toLinearMap : StrongDual ℝ E →ₗ[ℝ] (WeakDual ℝ E))
        simpa [Finset.sum_insert hi] using hi_conv.add (ht htts)
  have h_compact_sum :
      ∀ t : Finset ι, t ⊆ s →
        IsCompact (t.sum (fun i ↦ StrongDual.toWeakDual '' (∂ᶜ (f i)) x)) := by
    intro t hts
    induction t using Finset.induction_on with
    | empty =>
        simpa using isCompact_singleton (0 : WeakDual ℝ E)
    | @insert i t hi ht =>
        have his : i ∈ s := hts (by simp)
        have htts : t ⊆ s := by
          intro j hj
          exact hts (by simp [hj])
        have hi_compact :
            IsCompact (StrongDual.toWeakDual '' (∂ᶜ (f i)) x) :=
          isCompact_toWeakDual_image_clarkeDifferential_of_locallyLipschitzAt
            (f i) x (h_local i his)
        simpa [Finset.sum_insert hi] using (hi_compact.prod (ht htts)).image continuous_add
  have h_conv : Convex ℝ S := by
    simpa [S] using h_conv_sum s (by intro i hi; exact hi)
  have h_compact : IsCompact S := by
    simpa [S] using h_compact_sum s (by intro i hi; exact hi)
  have h_closed : IsClosed S := h_compact.isClosed
  have hξ_image : StrongDual.toWeakDual ξ ∈ S := by
    rw [WeakDual.mem_closedConvex_iff_eval_le h_conv h_closed]
    intro d
    obtain ⟨η, hηS, hηeval⟩ :=
      exists_mem_toWeakDual_image_finsetSum_clarkeDifferential_eval_eq s f x d h_local
    refine ⟨η, hηS, ?_⟩
    have hξ_support :
        ξ d ≤ clarkeDirectionalDerivReal (fun y ↦ s.sum fun i ↦ f i y) x d := by
      -- The main generalized gradient inequality becomes a real support bound after using
      -- local Lipschitzness of the finite sum.
      have hξE :
          (((ξ d : ℝ)) : EReal) ≤
            (((clarkeDirectionalDerivReal (fun y ↦ s.sum fun i ↦ f i y) x d : ℝ)) : EReal) := by
        simpa [coe_clarkeDirectionalDerivReal_of_locallyLipschitzAt
          (fun y ↦ s.sum fun i ↦ f i y) x d hsum_local] using
          (mem_clarkeDifferential_iff (fun y ↦ s.sum fun i ↦ f i y) x ξ).1 hξ d
      exact_mod_cast hξE
    calc
      (StrongDual.toWeakDual ξ) d = ξ d := by rfl
      _ ≤ clarkeDirectionalDerivReal (fun y ↦ s.sum fun i ↦ f i y) x d := hξ_support
      _ ≤ s.sum (fun i ↦ clarkeDirectionalDerivReal (f i) x d) := by
          exact clarkeDirectionalDerivReal_finsetSum_le_sum s f x d h_local
      _ = η d := hηeval.symm
  rcases (Set.mem_finsetSum (t := s)
      (f := fun i ↦ StrongDual.toWeakDual '' (∂ᶜ (f i)) x)
      (a := StrongDual.toWeakDual ξ)).1 hξ_image with ⟨η, hηmem, hηsum⟩
  have hpreimage :
      ∀ i ∈ s, ∃ ζ : StrongDual ℝ E, ζ ∈ (∂ᶜ (f i)) x ∧ StrongDual.toWeakDual ζ = η i := by
    intro i hi
    rcases hηmem hi with ⟨zeta0, hzeta0, hzeta0eq⟩
    exact ⟨zeta0, hzeta0, hzeta0eq⟩
  let zeta : ι → StrongDual ℝ E :=
    fun i ↦ if hi : i ∈ s then (hpreimage i hi).choose else 0
  have hζmem : ∀ i ∈ s, zeta i ∈ (∂ᶜ (f i)) x := by
    intro i hi
    dsimp [zeta]
    simp [hi, (hpreimage i hi).choose_spec.1]
  have hζeq : ∀ i ∈ s, StrongDual.toWeakDual (zeta i) = η i := by
    intro i hi
    dsimp [zeta]
    simp [hi, (hpreimage i hi).choose_spec.2]
  have hζsum :
      StrongDual.toWeakDual (∑ i ∈ s, zeta i) = StrongDual.toWeakDual ξ := by
    -- Sum the chosen strong-dual witnesses and compare after applying the weak-dual embedding.
    calc
      StrongDual.toWeakDual (∑ i ∈ s, zeta i)
          = ∑ i ∈ s, StrongDual.toWeakDual (zeta i) := by
              change
                (StrongDual.toWeakDual.toLinearMap : StrongDual ℝ E →ₗ[ℝ] (WeakDual ℝ E))
                    (∑ i ∈ s, zeta i) =
                  ∑ i ∈ s,
                    (StrongDual.toWeakDual.toLinearMap : StrongDual ℝ E →ₗ[ℝ] (WeakDual ℝ E)) (zeta i)
              rw [map_sum]
      _ = ∑ i ∈ s, η i := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          exact hζeq i hi
      _ = StrongDual.toWeakDual ξ := hηsum
  have hsum_eq : ∑ i ∈ s, zeta i = ξ := (StrongDual.toWeakDual_inj _ _).1 hζsum
  -- Pull the weak-dual decomposition back through the injective embedding.
  refine hsum_eq ▸ Set.finsetSum_mem_finsetSum s
    (fun i ↦ (∂ᶜ (f i)) x) zeta ?_
  intro i hi
  exact hζmem i hi
