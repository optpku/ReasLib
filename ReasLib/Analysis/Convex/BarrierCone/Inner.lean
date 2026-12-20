/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.EffectiveDomain
public import ReasLib.Analysis.Convex.SupportFunction.ExtendedReal
public import ReasLib.Analysis.Convex.InnerPolarCone
import ReasLib.Analysis.Convex.PositiveCone.Convexity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Barrier cones in real inner-product spaces

The barrier cone is the effective domain of the support function, consisting of the
directions whose inner products with points of the set are bounded above. It is a
convex cone invariant under translation, and it contains the negative polar cone.
For a bounded set it is the whole space, and for a positive cone it equals the
negative polar cone.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in
  Hilbert Spaces*, second edition (2017), Chapter 6.
-/

@[expose] public section

universe u

namespace Set

variable {𝓗 : Type u} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]

/-- The barrier cone of a set `C` in a real inner product space is the effective domain of
its primal support function. It consists of directions `u` for which the extended-real
supremum of `inner ℝ x u` over `x ∈ C` is strictly below positive infinity. -/
noncomputable def innerBarrierCone (C : Set 𝓗) : Set 𝓗 :=
  effective_domain (SupportFunction.support_function_primal C)

/-- A direction belongs to the barrier cone of `C` exactly when the primal support value
of `C` in that direction is strictly below positive infinity. -/
theorem mem_innerBarrierCone_iff {C : Set 𝓗} {u : 𝓗} :
    u ∈ innerBarrierCone C ↔ SupportFunction.support_function_primal C u < ⊤ := by
  rfl

open scoped InnerProductSpace Pointwise

private lemma primalSupport_le_of_inner_le {C : Set 𝓗} {u : 𝓗} {a : ℝ}
    (hbound : ∀ x ∈ C, ⟪x, u⟫_ℝ ≤ a) :
    SupportFunction.support_function_primal C u ≤ (a : EReal) := by
  -- Rewrite the support value as a supremum and show that `a` is an upper bound.
  rw [SupportFunction.support_function_primal_apply_eq_sSup]
  refine (isLUB_sSup _).2 ?_
  rintro _ ⟨x, hx, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (hbound x hx)

/-- A direction lies in the barrier cone exactly when the inner products with points of
the set have a real upper bound. -/
theorem mem_innerBarrierCone_iff_exists_upper_bound {C : Set 𝓗} {u : 𝓗} :
    u ∈ innerBarrierCone C ↔ ∃ a : ℝ, ∀ x ∈ C, ⟪x, u⟫_ℝ ≤ a := by
  constructor
  · intro hu
    rw [mem_innerBarrierCone_iff] at hu
    by_cases hC_nonempty : C.Nonempty
    · rcases hC_nonempty with ⟨x₀, hx₀⟩
      have hx₀_le : (⟪x₀, u⟫_ℝ : EReal) ≤ SupportFunction.support_function_primal C u := by
        rw [SupportFunction.support_function_primal_apply_eq_sSup]
        exact (isLUB_sSup _).1 (Set.mem_image_of_mem _ hx₀)
      have hσ_bot_ne : SupportFunction.support_function_primal C u ≠ ⊥ := by
        have hbot_lt : (⊥ : EReal) < SupportFunction.support_function_primal C u := by
          exact lt_of_lt_of_le (EReal.bot_lt_coe _) hx₀_le
        exact ne_of_gt hbot_lt
      have hσ_top_ne : SupportFunction.support_function_primal C u ≠ ⊤ := ne_of_lt hu
      refine ⟨(SupportFunction.support_function_primal C u).toReal, ?_⟩
      intro x hx
      have hx_le : (⟪x, u⟫_ℝ : EReal) ≤ SupportFunction.support_function_primal C u := by
        rw [SupportFunction.support_function_primal_apply_eq_sSup]
        exact (isLUB_sSup _).1 (Set.mem_image_of_mem _ hx)
      have hσ_real : ((SupportFunction.support_function_primal C u).toReal : EReal) = SupportFunction.support_function_primal C u := by
        exact EReal.coe_toReal hσ_top_ne hσ_bot_ne
      have hx_le' : (⟪x, u⟫_ℝ : EReal) ≤ (((SupportFunction.support_function_primal C u).toReal : ℝ) : EReal) := by
        rw [hσ_real]
        exact hx_le
      exact EReal.coe_le_coe_iff.mp hx_le'
    · refine ⟨0, ?_⟩
      intro x hx
      exact (hC_nonempty ⟨x, hx⟩).elim
  · rintro ⟨a, ha⟩
    rw [mem_innerBarrierCone_iff]
    have hsup : SupportFunction.support_function_primal C u ≤ (a : EReal) :=
      primalSupport_le_of_inner_le ha
    -- A finite real upper bound proves that the support value is strictly below `⊤`.
    exact lt_of_le_of_lt hsup (EReal.coe_lt_top a)

/-- If a set contains the natural-number ray `y + n • d` and `d` has positive inner product
with `u`, then `u` lies outside the barrier cone of the set. -/
lemma not_mem_innerBarrierCone_of_nat_ray {C : Set 𝓗} {y d u : 𝓗}
    (hray : ∀ n : ℕ, y + (n : ℝ) • d ∈ C) (hpos : 0 < ⟪d, u⟫_ℝ) :
    u ∉ innerBarrierCone C := by
  intro hu
  rcases mem_innerBarrierCone_iff_exists_upper_bound.1 hu with ⟨a, ha⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((a - ⟪y, u⟫_ℝ) / ⟪d, u⟫_ℝ)
  have hupper : ⟪y + (n : ℝ) • d, u⟫_ℝ ≤ a := ha _ (hray n)
  have hmul : a - ⟪y, u⟫_ℝ < (n : ℝ) * ⟪d, u⟫_ℝ := by
    exact (div_lt_iff₀ hpos).mp hn
  have hstrict : a < ⟪y + (n : ℝ) • d, u⟫_ℝ := by
    rw [inner_add_left, real_inner_smul_left]
    nlinarith
  linarith

/-- Subtracting a singleton from a set leaves its barrier cone unchanged, since it shifts
each directional upper bound by a real constant. -/
theorem innerBarrierCone_sub_singleton_eq {C : Set 𝓗} (p : 𝓗) :
    innerBarrierCone (C - ({p} : Set 𝓗)) = innerBarrierCone C := by
  ext u
  constructor
  · intro hu
    rw [mem_innerBarrierCone_iff_exists_upper_bound] at hu ⊢
    rcases hu with ⟨a, ha⟩
    refine ⟨a + ⟪p, u⟫_ℝ, ?_⟩
    intro y hy
    have hy_sub : y - p ∈ C - ({p} : Set 𝓗) := by
      exact Set.mem_sub.2 ⟨y, hy, p, by simp, rfl⟩
    have hbound := ha (y - p) hy_sub
    rw [inner_sub_left] at hbound
    linarith
  · intro hu
    rw [mem_innerBarrierCone_iff_exists_upper_bound] at hu ⊢
    rcases hu with ⟨a, ha⟩
    refine ⟨a - ⟪p, u⟫_ℝ, ?_⟩
    intro v hv
    rcases Set.mem_sub.1 hv with ⟨y, hy, w, hw, rfl⟩
    have hw' : w = p := by
      simpa using hw
    subst w
    have hbound := ha y hy
    rw [inner_sub_left]
    linarith

/-- The barrier cone of any set is convex. Taking a convex combination of directions
combines their real upper bounds with the same coefficients. -/
theorem convex_innerBarrierCone (C : Set 𝓗) :
    Convex ℝ (innerBarrierCone C) := by
  -- Rewrite convexity into the affine-combination form on barrier-cone bounds.
  rw [convex_iff_add_mem]
  intro u hu v hv a b ha hb _
  rw [mem_innerBarrierCone_iff_exists_upper_bound] at hu hv ⊢
  rcases hu with ⟨α, hα⟩
  rcases hv with ⟨β, hβ⟩
  refine ⟨a * α + b * β, ?_⟩
  intro x hx
  -- The inner product distributes over the affine combination, and the coefficients are nonnegative.
  calc
    ⟪x, a • u + b • v⟫_ℝ = a * ⟪x, u⟫_ℝ + b * ⟪x, v⟫_ℝ := by
      simp only [inner_add_right, real_inner_smul_right]
    _ ≤ a * α + b * β := by
      exact add_le_add (mul_le_mul_of_nonneg_left (hα x hx) ha)
        (mul_le_mul_of_nonneg_left (hβ x hx) hb)

/-- The barrier cone of any set is a strictly positive cone. Positive scaling of a
direction preserves finiteness of its support value. -/
theorem isPositiveCone_innerBarrierCone (C : Set 𝓗) :
    IsPositiveCone (innerBarrierCone C) := by
  have h0 : (0 : 𝓗) ∈ innerBarrierCone C := by
    -- The zero functional is bounded above by the real number `0`.
    rw [mem_innerBarrierCone_iff_exists_upper_bound]
    refine ⟨0, ?_⟩
    intro x hx
    simp
  have hAdd : innerBarrierCone C + innerBarrierCone C ⊆ innerBarrierCone C := by
    intro w hw
    rcases Set.mem_add.1 hw with ⟨u, hu, v, hv, rfl⟩
    rw [mem_innerBarrierCone_iff_exists_upper_bound] at hu hv ⊢
    rcases hu with ⟨α, hα⟩
    rcases hv with ⟨β, hβ⟩
    refine ⟨α + β, ?_⟩
    intro x hx
    -- Add the two pointwise upper bounds.
    calc
      ⟪x, u + v⟫_ℝ = ⟪x, u⟫_ℝ + ⟪x, v⟫_ℝ := by
        rw [inner_add_right]
      _ ≤ α + β := by
        linarith [hα x hx, hβ x hx]
  exact (Convex.isCone_iff_add_subset (convex_innerBarrierCone C) h0).2 hAdd

/-- The negative polar cone is contained in the barrier cone, since each of its
directions has zero as a real upper bound for its inner products on the set. -/
theorem polarCone_subset_innerBarrierCone (C : Set 𝓗) :
    polarCone C ⊆ innerBarrierCone C := by
  intro u hu
  rw [mem_polarCone_iff_forall_inner_nonpos] at hu
  rw [mem_innerBarrierCone_iff_exists_upper_bound]
  -- The polar inequality gives the uniform upper bound `0`.
  exact ⟨0, fun x hx ↦ hu x hx⟩

/-- The barrier cone of a bounded set is the whole space, since Cauchy–Schwarz gives
a real upper bound for the inner products in every direction. -/
theorem innerBarrierCone_eq_univ_of_bounded {C : Set 𝓗} (hC_bounded : Bornology.IsBounded C) :
    innerBarrierCone C = univ := by
  refine Set.eq_univ_iff_forall.mpr ?_
  intro u
  rw [mem_innerBarrierCone_iff_exists_upper_bound]
  rcases isBounded_iff_forall_norm_le.mp hC_bounded with ⟨R, hR⟩
  refine ⟨R * ‖u‖, ?_⟩
  intro x hx
  -- Cauchy-Schwarz turns the norm bound on `C` into a support bound in direction `u`.
  calc
    ⟪x, u⟫_ℝ ≤ ‖x‖ * ‖u‖ := real_inner_le_norm x u
    _ ≤ R * ‖u‖ := by
      exact mul_le_mul_of_nonneg_right (hR x hx) (norm_nonneg u)

/-- The barrier cone of a strictly positive cone equals its negative polar cone. Any
positive inner product on the cone becomes unbounded under positive dilations. -/
theorem innerBarrierCone_eq_polarCone_of_isPositiveCone {C : Set 𝓗} (hC_cone : IsPositiveCone C) :
    innerBarrierCone C = polarCone C := by
  ext u
  constructor
  · intro hu
    rw [mem_polarCone_iff_forall_inner_nonpos]
    intro x hx
    by_contra hxu
    have hpos : 0 < ⟪x, u⟫_ℝ := lt_of_not_ge hxu
    have hray : ∀ n : ℕ, x + (n : ℝ) • x ∈ C := by
      intro n
      have hn : 0 < (n : ℝ) + 1 := by positivity
      have hmul : ((n : ℝ) + 1) • x ∈ C :=
        hC_cone.smul_subset hn (Set.smul_mem_smul_set hx)
      simpa only [add_smul, one_smul, add_comm] using hmul
    exact not_mem_innerBarrierCone_of_nat_ray hray hpos hu
  · intro hu
    exact polarCone_subset_innerBarrierCone C hu

end Set
