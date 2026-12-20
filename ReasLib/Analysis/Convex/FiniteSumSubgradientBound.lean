/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib
public import ReasLib.Analysis.Convex.EffectiveDomain
public import ReasLib.Analysis.Convex.IntrinsicInterior
public import ReasLib.Analysis.Convex.SubdifferentialSum
public import ReasLib.Analysis.Convex.SubdifferentialBounded
public import ReasLib.Analysis.Convex.SubgradientNormBound

/-!
# Subgradient bounds for finite sums

For finitely many convex extended-real functions, a nonempty feasible set in
the interior of every effective domain supplies the relative-interior
qualification for the subdifferential sum rule. If the summands never take
negative infinity and their subgradients on the feasible set have norm bounds
`L i`, the subgradients of the sum have norm bound `∑ i, L i`. With positive
bounds, this sum is also a Lipschitz constant for the real-valued restriction
of the objective.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 8.
-/

universe u

open Metric
open scoped BigOperators Pointwise Topology

section SumObjective

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A nonempty feasible set contained in the interior of every effective
domain yields the relative-interior qualification needed for the finite-sum subdifferential rule.
-/
public lemma finset_sum_intrinsicInterior_nonempty_of_nonempty_subset_interior
    {m : ℕ} (f : Fin m → E → EReal) (C : Set E)
    (hC_nonempty : C.Nonempty)
    (hC_subset : ∀ i : Fin m, C ⊆ interior (effective_domain (f i))) :
    (⋂ i : Fin m, intrinsicInterior ℝ (effective_domain (f i))).Nonempty := by
  rcases hC_nonempty with ⟨x, hx⟩
  refine ⟨x, ?_⟩
  -- Every feasible point already lies in the interior of each effective domain.
  simp only [Set.mem_iInter]
  intro i
  exact interior_subset_intrinsicInterior (hC_subset i hx)

/--  if no summand ever takes the value `⊥`, then neither does their
finite sum. -/
public lemma finset_sum_ne_bot
    {m : ℕ} (f : Fin m → E → EReal)
    (hfi_ne_bot : ∀ i : Fin m, ∀ x : E, f i x ≠ ⊥) :
    ∀ x : E, (∑ i : Fin m, f i x) ≠ ⊥ := by
  induction m with
  | zero =>
      intro x
      simp
  | succ m ih =>
      intro x
      -- Split off the first summand and keep the tail finite by induction.
      rw [Fin.sum_univ_succ, EReal.add_ne_bot_iff]
      exact ⟨hfi_ne_bot 0 x, ih (fun i => f i.succ) (fun i => hfi_ne_bot i.succ) x⟩

/--  a point where every summand is finite also lies in the effective
domain of the finite sum objective. -/
public lemma finset_sum_ne_top_of_mem_effective_domain
    {m : ℕ} (f : Fin m → E → EReal)
    (hfi_ne_bot : ∀ i : Fin m, ∀ x : E, f i x ≠ ⊥) :
    ∀ {x : E}, (∀ i : Fin m, x ∈ effective_domain (f i)) → (∑ i : Fin m, f i x) ≠ ⊤ := by
  induction m with
  | zero =>
      intro x hx
      simp
  | succ m ih =>
      intro x hx
      -- Split off the first term and use finiteness of both summands.
      rw [Fin.sum_univ_succ]
      rw [EReal.add_ne_top_iff_ne_top₂ (hfi_ne_bot 0 x)
        (finset_sum_ne_bot (fun i => f i.succ) (fun i => hfi_ne_bot i.succ) x)]
      refine ⟨?_, ?_⟩
      · exact lt_top_iff_ne_top.mp (hx 0)
      · exact ih (fun i => f i.succ) (fun i => hfi_ne_bot i.succ) (fun i => hx i.succ)

/--  if `C` lies in the interior of every summand's effective domain,
then `C` also lies in the interior of the finite sum objective's effective domain. -/
public lemma finset_sum_subset_interior_effective_domain
    {m : ℕ} (f : Fin m → E → EReal) (C : Set E)
    (hfi_ne_bot : ∀ i : Fin m, ∀ x : E, f i x ≠ ⊥)
    (hC_subset : ∀ i : Fin m, C ⊆ interior (effective_domain (f i))) :
    C ⊆ interior (effective_domain (fun y ↦ ∑ i : Fin m, f i y)) := by
  let S : Set E := ⋂ i : Fin m, interior (effective_domain (f i))
  have hS_open : IsOpen S := by
    -- The common interior region is open because the index set is finite.
    simpa [S] using isOpen_iInter_of_finite (fun i : Fin m ↦ isOpen_interior)
  have hS_subset :
      S ⊆ effective_domain (fun y ↦ ∑ i : Fin m, f i y) := by
    intro x hx
    -- On the common interior region, every summand is finite, so the sum stays finite.
    simp only [S, Set.mem_iInter] at hx
    exact lt_top_iff_ne_top.mpr <|
      finset_sum_ne_top_of_mem_effective_domain f hfi_ne_bot (fun i ↦ interior_subset (hx i))
  have hS_interior :
      S ⊆ interior (effective_domain (fun y ↦ ∑ i : Fin m, f i y)) :=
    interior_maximal hS_subset hS_open
  intro x hx
  -- Every feasible point belongs to the common interior region.
  apply hS_interior
  simp only [S, Set.mem_iInter]
  intro i
  exact hC_subset i hx

/--  every subgradient of the finite sum objective on `C` has norm bounded
by the sum of the individual subgradient bounds. -/
public lemma finset_sum_subgradient_norm_le_on
    {m : ℕ} (f : Fin m → E → EReal) (C : Set E) (L : Fin m → ℝ)
    (hfi_ne_bot : ∀ i : Fin m, ∀ x : E, f i x ≠ ⊥)
    (hfi_convex : ∀ i : Fin m, is_convex_function (f i))
    (hC_nonempty : C.Nonempty)
    (hC_subset : ∀ i : Fin m, C ⊆ interior (effective_domain (f i)))
    (hbound : ∀ i : Fin m, ∀ ⦃x : E⦄, ∀ ⦃g : StrongDual ℝ E⦄,
      x ∈ C → g ∈ strongDualSubdifferential (f i) x → ‖g‖ ≤ L i) :
    ∀ ⦃x : E⦄, ∀ ⦃g : StrongDual ℝ E⦄,
      x ∈ C →
        g ∈ strongDualSubdifferential (fun y ↦ ∑ i : Fin m, f i y) x →
          ‖g‖ ≤ ∑ i : Fin m, L i := by
  intro x g hx hg
  let F : Fin m → E → EReal := f
  have hqual :=
    finset_sum_intrinsicInterior_nonempty_of_nonempty_subset_interior f C hC_nonempty hC_subset
  have h_ne_bot' : ∀ i : Fin m, ∀ y : E, F i y ≠ ⊥ := hfi_ne_bot
  have hconvex' : ∀ i : Fin m, is_convex_function (F i) := hfi_convex
  have hqual' : (⋂ i : Fin m, intrinsicInterior ℝ (effective_domain (F i))).Nonempty := by
    simpa [F] using hqual
  have hsum_F :
      ∂ₛ (fun y ↦ ∑ i : Fin m, F i y)(x) = ∑ i : Fin m, ∂ₛ (F i)(x) := by
    exact
      StrongDualSubdifferential.sum_eq_of_intrinsicInterior
        F x h_ne_bot' hconvex' hqual'
  -- Rewrite the subgradient of the sum into the pointwise sum of the individual subgradients.
  have hsum :
      strongDualSubdifferential (fun y ↦ ∑ i : Fin m, f i y) x =
        ∑ i : Fin m, strongDualSubdifferential (f i) x := by
    simpa [F] using hsum_F
  rw [hsum] at hg
  rcases (Set.mem_fintype_sum
      (f := fun i : Fin m ↦ strongDualSubdifferential (f i) x) (a := g)).1 hg with
    ⟨g', hg', rfl⟩
  -- Bound the norm of the sum by the sum of the norms, then use the individual estimates.
  calc
    ‖∑ i : Fin m, g' i‖ ≤ ∑ i : Fin m, ‖g' i‖ := by
      simpa using (norm_sum_le (Finset.univ : Finset (Fin m)) g')
    _ ≤ ∑ i : Fin m, L i := by
      exact Finset.sum_le_sum (fun i _ ↦ hbound i hx (hg' i))

/--  if each summand `f i` is convex, the feasible set `C` lies in the interior of
each effective domain, and every subgradient of `f i` on `C` has norm at most `L i > 0`, then the
sum objective `x ↦ ∑ i, f i x` satisfies Assumption 8.12 with Lipschitz constant `∑ i, L i`. -/
public theorem finset_sum_satisfies_subgradient_norm_bound
    {m : ℕ} (hm : 0 < m) (f : Fin m → E → EReal) (C : Set E) (L : Fin m → ℝ)
    (hfi_ne_bot : ∀ i : Fin m, ∀ x : E, f i x ≠ ⊥)
    (hfi_convex : ∀ i : Fin m, is_convex_function (f i))
    (hC_nonempty : C.Nonempty)
    (hC_subset : ∀ i : Fin m, C ⊆ interior (effective_domain (f i)))
    (hL_pos : ∀ i : Fin m, 0 < L i)
    (hbound : ∀ i : Fin m, ∀ ⦃x : E⦄, ∀ ⦃g : StrongDual ℝ E⦄,
      x ∈ C → g ∈ strongDualSubdifferential (f i) x → ‖g‖ ≤ L i) :
    0 < ∑ i : Fin m, L i ∧
      ∀ ⦃x : E⦄, ∀ ⦃g : StrongDual ℝ E⦄,
        x ∈ C →
          g ∈ strongDualSubdifferential (fun y ↦ ∑ i : Fin m, f i y) x →
            ‖g‖ ≤ ∑ i : Fin m, L i := by
  constructor
  · let i0 : Fin m := ⟨0, hm⟩
    -- One strictly positive summand already forces the whole finite sum to be positive.
    calc
      0 < L i0 := hL_pos i0
      _ ≤ ∑ i : Fin m, L i := by
        exact Finset.single_le_sum (fun i _ ↦ (hL_pos i).le) (by simp [i0])
  · -- The finite-sum subgradient decomposition gives the desired norm estimate.
    exact
      finset_sum_subgradient_norm_le_on f C L
        hfi_ne_bot hfi_convex hC_nonempty hC_subset hbound

/-- The finite-valued restriction of a finite-sum objective is Lipschitz continuous
on `C` with Lipschitz constant `∑ i, L i`. -/
public theorem lipschitzOnWith_toReal_finset_sum_of_subgradient_bounds
    {m : ℕ} (f : Fin m → E → EReal) (C : Set E) (L : Fin m → ℝ)
    (hfi_ne_bot : ∀ i : Fin m, ∀ x : E, f i x ≠ ⊥)
    (hfi_convex : ∀ i : Fin m, is_convex_function (f i))
    (hC_nonempty : C.Nonempty)
    (hC_subset : ∀ i : Fin m, C ⊆ interior (effective_domain (f i)))
    (hL_pos : ∀ i : Fin m, 0 < L i)
    (hbound : ∀ i : Fin m, ∀ ⦃x : E⦄, ∀ ⦃g : StrongDual ℝ E⦄,
      x ∈ C → g ∈ strongDualSubdifferential (f i) x → ‖g‖ ≤ L i) :
    LipschitzOnWith (Real.toNNReal (∑ i : Fin m, L i))
      (fun x ↦ ((∑ i : Fin m, f i x)).toReal) C := by
  have hsum_subset :
      C ⊆ interior (effective_domain (fun y ↦ ∑ i : Fin m, f i y)) :=
    finset_sum_subset_interior_effective_domain f C hfi_ne_bot hC_subset
  have hsum_nonneg : 0 ≤ ∑ i : Fin m, L i := by
    exact Finset.sum_nonneg (fun i _ ↦ (hL_pos i).le)
  refine lipschitzOnWith_toReal_of_subdifferential_norm_le_on
      (fun y ↦ ∑ i : Fin m, f i y) C (Real.toNNReal (∑ i : Fin m, L i))
      (fun x _ ↦ finset_sum_ne_bot f hfi_ne_bot x)
      ?_ hsum_subset ?_
  · simpa using
      is_convex_function_fintype_nonneg_weighted_sum hfi_convex hfi_ne_bot (fun _ ↦ 1)
  intro x g hx hg
  simpa [Real.toNNReal_of_nonneg hsum_nonneg] using
    finset_sum_subgradient_norm_le_on f C L
      hfi_ne_bot hfi_convex hC_nonempty hC_subset hbound hx hg

end SumObjective

section PackagedBound

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The canonical subgradient-norm-bound package attached to a finite sum objective. -/
public def finset_sum_subgradientNormBoundOn
    {m : ℕ} (hm : 0 < m) (f : Fin m → E → EReal) (C : Set E) (L : Fin m → ℝ)
    (hfi_ne_bot : ∀ i : Fin m, ∀ x : E, f i x ≠ ⊥)
    (hfi_convex : ∀ i : Fin m, is_convex_function (f i))
    (hC_nonempty : C.Nonempty)
    (hC_subset : ∀ i : Fin m, C ⊆ interior (effective_domain (f i)))
    (hL_pos : ∀ i : Fin m, 0 < L i)
    (hbound : ∀ i : Fin m, ∀ ⦃x : E⦄, ∀ ⦃g : StrongDual ℝ E⦄,
      x ∈ C → g ∈ strongDualSubdifferential (f i) x → ‖g‖ ≤ L i) :
    SubgradientNormBoundOn (fun y ↦ ∑ i : Fin m, f i y) C :=
  { L_f := ∑ i : Fin m, L i
    L_f_pos :=
      (finset_sum_satisfies_subgradient_norm_bound hm f C L
        hfi_ne_bot hfi_convex hC_nonempty hC_subset hL_pos hbound).1
    norm_le := fun hx hg ↦
      (finset_sum_satisfies_subgradient_norm_bound hm f C L
        hfi_ne_bot hfi_convex hC_nonempty hC_subset hL_pos hbound).2 hx hg }

end PackagedBound
