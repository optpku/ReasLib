/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Calculus.LocalInvariantGraph.ExplicitContraction.MetricTopSectionAnalyticBasics
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import ReasLib.Analysis.Calculus.LocalInvariantGraph.FaaDiBruno
public section
noncomputable section
open scoped BigOperators NNReal Topology
open Filter Set
universe u
namespace LocalInvariantGraph
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-! ## The atomic term in the center-map Faà-di-Bruno formula

We apply Mathlib's scalar Faà-di-Bruno formula to the composition `ζ ∘ Φ`, where
`Φ := d.centerMap ζ : ℝ → ℝ` and `ζ : ℝ → X`.  The Faà-di-Bruno sum ranges over ordered
finpartitions `c : OrderedFinpartition m`; the single term with `c.length = m` (the *atomic*
partition, all part sizes `= 1`) is isolated and collapsed to `(deriv Φ u)^m • iteratedDeriv m ζ`,
while every other term has `c.length ≠ m` (equivalently `c.length < m`).

We chose the **collapsed** form for the atomic term: `(deriv Φ u) ^ m • iteratedDeriv m ζ (Φ u)`.
The remainder sum is exactly over `{c | c.length ≠ m}`.

The companion continuity fact for the remainder needs only that `ζ` and `Φ` are `Cᵐ`
(both supplied): each remainder summand is a continuous multilinear map `iteratedFDeriv ℝ c.length ζ`
of order `c.length < m` (continuous since `ζ` is `Cᵐ`), evaluated at a continuously varying tuple
whose entries are `iteratedDeriv (c.partSize j) Φ` with `c.partSize j ≤ m` (continuous since `Φ`
is `Cᵐ`).  No `C¹` control on the remainder itself is assumed.
-/

/-- The order-`m` iterated derivative of the
composition `ζ ∘ (centerMap ζ)` splits into the isolated atomic top term
`(deriv Φ u)^m • iteratedDeriv m ζ (Φ u)` plus the Faà-di-Bruno remainder over all
non-atomic ordered finpartitions (`c.length ≠ m`). -/
theorem iteratedDeriv_zeta_comp_centerMap_atomic_split
    (d : MetricGraphTransformData X)
    (ζ : SmallLipschitzGraph X d.radius d.slope)
    (m : ℕ) (hmν : m ≤ d.nu) (hprev : ContDiff ℝ m (ζ : ℝ → X)) (u : ℝ) :
    iteratedDeriv m ((ζ : ℝ → X) ∘ d.centerMap ζ) u
      = (deriv (d.centerMap ζ) u) ^ m • iteratedDeriv m (ζ : ℝ → X) (d.centerMap ζ u)
        + ∑ c ∈ (Finset.univ.filter (fun c : OrderedFinpartition m ↦ c.length ≠ m)),
            iteratedFDeriv ℝ c.length (ζ : ℝ → X) (d.centerMap ζ u)
              (fun j ↦ iteratedDeriv (c.partSize j) (d.centerMap ζ) u) := by
  -- Smoothness of `Φ = centerMap ζ`.
  have hmν_with_top : (m : WithTop ℕ∞) ≤ d.nu := by
    exact_mod_cast hmν
  have hΦ : ContDiff ℝ m (d.centerMap ζ) :=
    centerMap_contDiff_of_prev d ζ hmν_with_top hprev
  -- Faà-di-Bruno.
  have hfdb := iteratedDeriv_vcomp_eq_sum_orderedFinpartition
    (g := (ζ : ℝ → X)) (f := d.centerMap ζ) (i := m) (x := u)
    (hprev.contDiffAt) (hΦ.contDiffAt) le_rfl
  rw [hfdb]
  -- Split off the atomic term.
  have hmem : OrderedFinpartition.atomic m ∈ (Finset.univ : Finset (OrderedFinpartition m)) :=
    Finset.mem_univ _
  rw [← Finset.add_sum_erase _ _ hmem]
  -- Identify the atomic summand and simplify it.
  have hatomic :
      iteratedFDeriv ℝ (OrderedFinpartition.atomic m).length (ζ : ℝ → X) (d.centerMap ζ u)
          (fun j ↦ iteratedDeriv ((OrderedFinpartition.atomic m).partSize j) (d.centerMap ζ) u)
        = (deriv (d.centerMap ζ) u) ^ m • iteratedDeriv m (ζ : ℝ → X) (d.centerMap ζ u) := by
    -- `atomic m` has `length = m` and every `partSize = 1`, so the tuple is `fun _ ↦ deriv Φ u`.
    have hlen : (OrderedFinpartition.atomic m).length = m := by
      simp [OrderedFinpartition.atomic]
    have htuple :
        (fun j : Fin (OrderedFinpartition.atomic m).length ↦
            iteratedDeriv ((OrderedFinpartition.atomic m).partSize j) (d.centerMap ζ) u)
          = fun _ ↦ deriv (d.centerMap ζ) u := by
      funext j
      simp [OrderedFinpartition.atomic, iteratedDeriv_one]
    -- Rewrite the multilinear map at the correct order via `hlen`.
    rw [htuple]
    -- Collapse via `map_smul_univ`: `w (fun _ ↦ (deriv Φ u) • 1) = (∏ deriv Φ u) • w (fun _ ↦ 1)`.
    have hscale :
        iteratedFDeriv ℝ (OrderedFinpartition.atomic m).length (ζ : ℝ → X) (d.centerMap ζ u)
            (fun _ ↦ deriv (d.centerMap ζ) u)
          = (deriv (d.centerMap ζ) u) ^ (OrderedFinpartition.atomic m).length •
              iteratedFDeriv ℝ (OrderedFinpartition.atomic m).length (ζ : ℝ → X) (d.centerMap ζ u)
                (fun _ ↦ (1 : ℝ)) := by
      have := (iteratedFDeriv ℝ (OrderedFinpartition.atomic m).length (ζ : ℝ → X)
        (d.centerMap ζ u)).map_smul_univ
        (fun _ : Fin (OrderedFinpartition.atomic m).length ↦ deriv (d.centerMap ζ) u)
        (fun _ ↦ (1 : ℝ))
      simpa using this
    rw [hscale, hlen]
    rw [iteratedDeriv_eq_iteratedFDeriv_ones (ζ : ℝ → X) m (d.centerMap ζ u)]
  rw [hatomic]
  -- The remaining sum over `univ.erase (atomic m)` equals the sum over `c.length ≠ m`.
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext c
  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, and_true, true_and,
    ne_eq, GraphIterateBounds.orderedPartition_length_eq_iff_atomic]

/-- At a point where the center-map derivative is nonzero, the order-`m` graph derivative
at the image point is the composition derivative minus the non-atomic Faà-di-Bruno sum,
scaled by the inverse center derivative to the power `m`. -/
theorem iteratedDeriv_zeta_comp_centerMap_solved_atomic
    (d : MetricGraphTransformData X)
    (ζ : SmallLipschitzGraph X d.radius d.slope)
    (m : ℕ) (hmν : m ≤ d.nu) (hprev : ContDiff ℝ m (ζ : ℝ → X)) (u : ℝ)
    (hderiv : deriv (d.centerMap ζ) u ≠ 0) :
    iteratedDeriv m (ζ : ℝ → X) (d.centerMap ζ u) =
      (deriv (d.centerMap ζ) u)⁻¹ ^ m •
        (iteratedDeriv m ((ζ : ℝ → X) ∘ d.centerMap ζ) u -
          ∑ c ∈ (Finset.univ.filter (fun c : OrderedFinpartition m ↦ c.length ≠ m)),
            iteratedFDeriv ℝ c.length (ζ : ℝ → X) (d.centerMap ζ u)
              (fun j ↦ iteratedDeriv (c.partSize j) (d.centerMap ζ) u)) := by
  have hsplit := iteratedDeriv_zeta_comp_centerMap_atomic_split d ζ m hmν hprev u
  have hpow : (deriv (d.centerMap ζ) u)⁻¹ ^ m *
      (deriv (d.centerMap ζ) u) ^ m = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero m hderiv)]
  calc
    iteratedDeriv m (ζ : ℝ → X) (d.centerMap ζ u) =
        1 • iteratedDeriv m (ζ : ℝ → X) (d.centerMap ζ u) :=
      (one_smul ℝ _).symm
    _ = ((deriv (d.centerMap ζ) u)⁻¹ ^ m *
          (deriv (d.centerMap ζ) u) ^ m) •
        iteratedDeriv m (ζ : ℝ → X) (d.centerMap ζ u) := by rw [hpow]
    _ = (deriv (d.centerMap ζ) u)⁻¹ ^ m •
        ((deriv (d.centerMap ζ) u) ^ m •
          iteratedDeriv m (ζ : ℝ → X) (d.centerMap ζ u)) := by rw [mul_smul]
    _ = (deriv (d.centerMap ζ) u)⁻¹ ^ m •
        (iteratedDeriv m ((ζ : ℝ → X) ∘ d.centerMap ζ) u -
          ∑ c ∈ (Finset.univ.filter (fun c : OrderedFinpartition m ↦ c.length ≠ m)),
            iteratedFDeriv ℝ c.length (ζ : ℝ → X) (d.centerMap ζ u)
              (fun j ↦ iteratedDeriv (c.partSize j) (d.centerMap ζ) u)) := by
      congr 1
      rw [hsplit]
      abel

/-- For a fixed graph in a complete space, differentiating the right-hand side of the
fixed-graph equation and subtracting the non-atomic Faà-di-Bruno sum gives the order-`m`
graph derivative at the image point after scaling by the inverse center derivative
at the input point to the power `m`, provided that derivative is nonzero. -/
theorem iteratedDeriv_fixedGraph_equation_solved_atomic
    [CompleteSpace X]
    (d : MetricGraphTransformData X)
    (ζ : SmallLipschitzGraph X d.radius d.slope)
    (hfixed : d.transform ζ = ζ)
    (m : ℕ) (hmν : m ≤ d.nu) (hprev : ContDiff ℝ m (ζ : ℝ → X)) (u : ℝ)
    (hderiv : deriv (d.centerMap ζ) u ≠ 0) :
    iteratedDeriv m (ζ : ℝ → X) (d.centerMap ζ u) =
      (deriv (d.centerMap ζ) u)⁻¹ ^ m •
        (iteratedDeriv m (fun y ↦ d.L ((ζ : ℝ → X) y) +
            (d.R (y, (ζ : ℝ → X) y)).2) u -
          ∑ c ∈ (Finset.univ.filter (fun c : OrderedFinpartition m ↦ c.length ≠ m)),
            iteratedFDeriv ℝ c.length (ζ : ℝ → X) (d.centerMap ζ u)
              (fun j ↦ iteratedDeriv (c.partSize j) (d.centerMap ζ) u)) := by
  have hsolved := iteratedDeriv_zeta_comp_centerMap_solved_atomic
    d ζ m hmν hprev u hderiv
  have hfixedFunction :
      ((ζ : ℝ → X) ∘ d.centerMap ζ) =
        (fun y ↦ d.L ((ζ : ℝ → X) y) + (d.R (y, (ζ : ℝ → X) y)).2) := by
    funext y
    exact d.fixedGraph_equation ζ hfixed y
  have htransport := congrArg (fun f : ℝ → X ↦ iteratedDeriv m f u) hfixedFunction
  rw [htransport] at hsolved
  exact hsolved

/-- The Faà-di-Bruno remainder (sum over non-atomic
ordered finpartitions) is a continuous function of `u`.  Uses only that `ζ` and `Φ = centerMap ζ`
are `Cᵐ`: each summand is a continuous order-`c.length` (`< m`) multilinear jet of `ζ` composed
with the continuous `Φ`, evaluated at a continuously varying tuple of iterated `Φ`-derivatives of
orders `c.partSize j ≤ m`. -/
theorem iteratedDeriv_zeta_comp_centerMap_remainder_continuous
    (d : MetricGraphTransformData X)
    (ζ : SmallLipschitzGraph X d.radius d.slope)
    (m : ℕ) (hmν : m ≤ d.nu) (hprev : ContDiff ℝ m (ζ : ℝ → X)) :
    Continuous (fun u ↦ ∑ c ∈ (Finset.univ.filter (fun c : OrderedFinpartition m ↦ c.length ≠ m)),
      iteratedFDeriv ℝ c.length (ζ : ℝ → X) (d.centerMap ζ u)
        (fun j ↦ iteratedDeriv (c.partSize j) (d.centerMap ζ) u)) := by
  have hmν_with_top : (m : WithTop ℕ∞) ≤ d.nu := by
    exact_mod_cast hmν
  have hΦ : ContDiff ℝ m (d.centerMap ζ) :=
    centerMap_contDiff_of_prev d ζ hmν_with_top hprev
  apply continuous_finsetSum
  intro c hc
  -- From the filter membership: `c.length ≠ m`, hence `c.length < m` (since `length ≤ m`).
  rw [Finset.mem_filter] at hc
  have hlt : c.length < m := lt_of_le_of_ne c.length_le hc.2
  -- Continuity of the multilinear jet `u ↦ iteratedFDeriv ℝ c.length ζ (Φ u)`.
  have hjet : Continuous (fun u : ℝ ↦ iteratedFDeriv ℝ c.length (ζ : ℝ → X) (d.centerMap ζ u)) := by
    have hlt_with_top : (c.length : WithTop ℕ∞) ≤ m := by
      exact_mod_cast hlt.le
    have hcont : Continuous (fun y : ℝ ↦ iteratedFDeriv ℝ c.length (ζ : ℝ → X) y) :=
      hprev.continuous_iteratedFDeriv hlt_with_top
    exact hcont.comp hΦ.continuous
  -- Continuity of the evaluation tuple `u ↦ (fun j ↦ iteratedDeriv (c.partSize j) Φ u)`.
  have hvec : Continuous
      (fun u : ℝ ↦ (fun j ↦ iteratedDeriv (c.partSize j) (d.centerMap ζ) u)) := by
    apply continuous_pi
    intro j
    have hpart_with_top : (c.partSize j : WithTop ℕ∞) ≤ m := by
      exact_mod_cast c.partSize_le j
    exact hΦ.continuous_iteratedDeriv (c.partSize j) hpart_with_top
  -- The evaluation of a continuous multilinear map on a continuously varying vector is continuous.
  exact hjet.eval hvec

/-- If the graph is `Cʳ` and `2 ≤ r ≤ d.nu`, the order-`r` center-map Faà-di-Bruno
sum over partitions of length different from `r` and `1` is `C¹`. These exclusions
leave one derivative for the outer jet and each inner derivative. -/
theorem iteratedDeriv_zeta_comp_centerMap_length_one_residual_contDiff
    (d : MetricGraphTransformData X)
    (ζ : SmallLipschitzGraph X d.radius d.slope)
    {r : ℕ} (hr : 2 ≤ r) (hrν : r ≤ d.nu)
    (hprev : ContDiff ℝ r (ζ : ℝ → X)) :
    ContDiff ℝ 1 (fun u ↦ ∑ c ∈ (Finset.univ.filter
        (fun c : OrderedFinpartition r ↦ c.length ≠ r ∧ c.length ≠ 1)),
      iteratedFDeriv ℝ c.length (ζ : ℝ → X) (d.centerMap ζ u)
        (fun j ↦ iteratedDeriv (c.partSize j) (d.centerMap ζ) u)) := by
  have hrν_with_top : (r : WithTop ℕ∞) ≤ d.nu := by
    exact_mod_cast hrν
  have hcenter : ContDiff ℝ r (d.centerMap ζ) :=
    centerMap_contDiff_of_prev d ζ hrν_with_top hprev
  apply ContDiff.sum
  intro c hc
  rw [Finset.mem_filter] at hc
  exact Internal.orderedFinpartition_summand_contDiff_one
    (ζ : ℝ → X) (d.centerMap ζ) hr hprev hcenter c hc.2.1 hc.2.2

/-- If the graph is `Cᵐ` and `m ≤ d.nu`, the non-atomic order-`m` Faà-di-Bruno
sum for the center-map composition has a uniform norm bound on every compact
set of center coordinates. -/
theorem iteratedDeriv_zeta_comp_centerMap_remainder_norm_bound_on_compact
    (d : MetricGraphTransformData X)
    (ζ : SmallLipschitzGraph X d.radius d.slope)
    (m : ℕ) (hmν : m ≤ d.nu) (hprev : ContDiff ℝ m (ζ : ℝ → X))
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ C : ℝ, ∀ u ∈ K,
      ‖∑ c ∈ (Finset.univ.filter (fun c : OrderedFinpartition m ↦ c.length ≠ m)),
        iteratedFDeriv ℝ c.length (ζ : ℝ → X) (d.centerMap ζ u)
          (fun j ↦ iteratedDeriv (c.partSize j) (d.centerMap ζ) u)‖ ≤ C := by
  let remainder : ℝ → X := fun u ↦
    ∑ c ∈ (Finset.univ.filter (fun c : OrderedFinpartition m ↦ c.length ≠ m)),
      iteratedFDeriv ℝ c.length (ζ : ℝ → X) (d.centerMap ζ u)
        (fun j ↦ iteratedDeriv (c.partSize j) (d.centerMap ζ) u)
  have hcontinuous : Continuous remainder := by
    simpa only [remainder] using
      iteratedDeriv_zeta_comp_centerMap_remainder_continuous d ζ m hmν hprev
  have hnorm : ContinuousOn (fun u ↦ ‖remainder u‖) K :=
    hcontinuous.continuousOn.norm
  obtain ⟨C, hC⟩ := hK.bddAbove_image hnorm
  refine ⟨C, ?_⟩
  intro u hu
  have hbound := hC ⟨u, hu, rfl⟩
  simpa only [remainder] using hbound

/-- For a fixed graph in a complete space, the order-`m` derivative of the right-hand
side of the fixed-graph equation is the atomic center-map term plus the sum over
non-atomic ordered finpartitions. -/
theorem iteratedDeriv_fixedGraph_equation_atomic_split
    [CompleteSpace X]
    (d : MetricGraphTransformData X)
    (ζ : SmallLipschitzGraph X d.radius d.slope)
    (hfixed : d.transform ζ = ζ)
    (m : ℕ) (hmν : m ≤ d.nu) (hprev : ContDiff ℝ m (ζ : ℝ → X)) (u : ℝ) :
    iteratedDeriv m (fun y ↦ d.L ((ζ : ℝ → X) y) + (d.R (y, (ζ : ℝ → X) y)).2) u =
      (deriv (d.centerMap ζ) u) ^ m • iteratedDeriv m (ζ : ℝ → X) (d.centerMap ζ u)
        + ∑ c ∈ (Finset.univ.filter (fun c : OrderedFinpartition m ↦ c.length ≠ m)),
            iteratedFDeriv ℝ c.length (ζ : ℝ → X) (d.centerMap ζ u)
              (fun j ↦ iteratedDeriv (c.partSize j) (d.centerMap ζ) u) := by
  have hfixedFunction :
      ((ζ : ℝ → X) ∘ d.centerMap ζ) =
        (fun y ↦ d.L ((ζ : ℝ → X) y) + (d.R (y, (ζ : ℝ → X) y)).2) := by
    funext y
    exact d.fixedGraph_equation ζ hfixed y
  have htransport := congrArg (fun f : ℝ → X ↦ iteratedDeriv m f u) hfixedFunction
  calc
    iteratedDeriv m (fun y ↦ d.L ((ζ : ℝ → X) y) + (d.R (y, (ζ : ℝ → X) y)).2) u =
        iteratedDeriv m ((ζ : ℝ → X) ∘ d.centerMap ζ) u := htransport.symm
    _ = (deriv (d.centerMap ζ) u) ^ m • iteratedDeriv m (ζ : ℝ → X) (d.centerMap ζ u)
          + ∑ c ∈ (Finset.univ.filter (fun c : OrderedFinpartition m ↦ c.length ≠ m)),
              iteratedFDeriv ℝ c.length (ζ : ℝ → X) (d.centerMap ζ u)
                (fun j ↦ iteratedDeriv (c.partSize j) (d.centerMap ζ) u) :=
      iteratedDeriv_zeta_comp_centerMap_atomic_split d ζ m hmν hprev u

end LocalInvariantGraph
