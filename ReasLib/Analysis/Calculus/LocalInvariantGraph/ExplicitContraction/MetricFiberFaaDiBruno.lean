/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Calculus.LocalInvariantGraph.ExplicitContraction.MetricFiberDerivative
public import ReasLib.Analysis.Calculus.LocalInvariantGraph.ExplicitContraction.MetricTopSectionCore
public import ReasLib.Analysis.Calculus.LocalInvariantGraph.ExplicitContraction.MetricTopSectionAnalyticBasics
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public section
noncomputable section
open scoped NNReal Topology
open Filter Set
universe u
namespace LocalInvariantGraph
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-! ## Faà di Bruno expansion of the metric fiber remainder

For a graph `ζ`, let `pair u = (u, ζ u)` and `G = Prod.snd ∘ d.R`. The fiber
remainder is the composition `G ∘ pair`. The vector-valued Faà di Bruno formula
for a scalar-domain curve expands its order-`m` derivative into a sum over ordered
finpartitions of `m`.

The atomic partition consists entirely of singletons. Its summand is the order-`m`
Fréchet derivative of `G` at `pair u` with the first derivative of `pair` in each
slot. The complementary sum runs over partitions of length different from `m`.
At orders `m ≥ 2`, the length-one partition in this sum supplies the term involving
the highest inner derivative. That term is the fiber derivative applied to the
order-`m` derivative of the graph.

The split holds with `m ≤ d.nu` and a `C^m` graph, which also suffice for continuity
of the complementary sum. Under the successor-order bounds, the origin split
evaluates the same expansion at zero. At first order the derivative splits into
center and fiber contributions. If the graph is differentiable at zero and
`HasFDerivAt d.R (LocalCutoff.centerStable d.L) (0, 0)` holds, the center contribution
vanishes at zero.
-/

/-- Among ordered finpartitions of `m`, the only one whose `length` equals `m` is the
atomic partition, whose parts are all singletons. -/
private theorem orderedFinpartition_length_eq_iff_atomic
    {m : ℕ} (c : OrderedFinpartition m) :
    c.length = m ↔ c = OrderedFinpartition.atomic m := by
  constructor
  · intro hlen
    -- With `length = m`, the `m` part sizes (each `≥ 1`) sum to `m`, hence all equal `1`.
    have hsum : ∑ j, c.partSize j = m := by
      have h : ∑ (j : Fin c.length), ∑ _r : Fin (c.partSize j), (1 : ℕ) = ∑ _i : Fin m, (1 : ℕ) :=
        c.sum_sigma_eq_sum (fun _ => (1 : ℕ))
      simpa using h
    have hall : ∀ j, c.partSize j = 1 := by
      intro j
      have hle : ∀ k, 1 ≤ c.partSize k := fun k => c.partSize_pos k
      by_contra hne
      have hlt : 1 < c.partSize j := lt_of_le_of_ne (hle j) (Ne.symm hne)
      have hcard : (Finset.univ : Finset (Fin c.length)).card = m := by simp [hlen]
      have hgt : ∑ k, c.partSize k > ∑ _k : Fin c.length, (1 : ℕ) := by
        refine Finset.sum_lt_sum (fun k _ => hle k) ⟨j, Finset.mem_univ j, hlt⟩
      simp only [Finset.sum_const, hcard, smul_eq_mul, mul_one] at hgt
      omega
    -- Destructure `c` and substitute the length equality, so the ambient `Fin m` and the
    -- part-index type `Fin length` become the same `Fin m`; then the greatest-element self-map
    -- `j ↦ emb j 0` of `Fin m` is strictly monotone, hence the identity.
    rcases c with ⟨length, partSize, hpos, emb, hmono, hpmono, hdisj, hcov⟩
    dsimp only at hlen hall
    subst length
    obtain rfl : partSize = fun _ ↦ 1 := funext hall
    have hg : StrictMono (fun j : Fin m => emb j ⟨1 - 1, Nat.sub_one_lt_of_lt (hpos j)⟩) := hpmono
    have hid : ∀ j : Fin m, emb j ⟨1 - 1, Nat.sub_one_lt_of_lt (hpos j)⟩ = j := by
      have hfun : (fun j : Fin m => emb j ⟨1 - 1, Nat.sub_one_lt_of_lt (hpos j)⟩) = id :=
        le_antisymm hg.le_id hg.id_le
      intro j; exact congrFun hfun j
    -- Every `emb j : Fin 1 → Fin m` is determined by its value at `0`, which equals `j`.
    have hemb : ∀ (j : Fin m) (r : Fin 1), emb j r = j := by
      intro j r
      have hr : r = ⟨1 - 1, Nat.sub_one_lt_of_lt (hpos j)⟩ := Subsingleton.elim _ _
      rw [hr]; exact hid j
    simpa [OrderedFinpartition.ext_iff, OrderedFinpartition.atomic, funext_iff,
      Fin.forall_fin_one] using hemb
  · intro h; subst h; simp [OrderedFinpartition.atomic]

/-- If `m ≤ d.nu` and the graph is `C^m`, the order-`m` derivative of the fiber
remainder is the outer order-`m` derivative applied to the repeated graph-curve
tangent, plus the Faà di Bruno sum over partitions of length different from `m`. -/
theorem iteratedDeriv_fiber_remainder_atomic_split_of_contDiff
    (d : MetricGraphTransformData X)
    (ζ : SmallLipschitzGraph X d.radius d.slope)
    (m : ℕ) (hmν : m ≤ d.nu) (hprev : ContDiff ℝ m (ζ : ℝ → X)) (u : ℝ) :
    iteratedDeriv m
      ((fun z : ℝ × X ↦ (d.R z).2) ∘ (fun y : ℝ ↦ (y, (ζ : ℝ → X) y))) u
      = iteratedFDeriv ℝ m (fun z : ℝ × X ↦ (d.R z).2) (u, (ζ : ℝ → X) u)
          (fun _ : Fin m ↦
            iteratedDeriv 1 (fun y : ℝ ↦ (y, (ζ : ℝ → X) y)) u)
        + ∑ c ∈ (Finset.univ.filter (fun c : OrderedFinpartition m ↦ c.length ≠ m)),
            iteratedFDeriv ℝ c.length (fun z : ℝ × X ↦ (d.R z).2)
              (u, (ζ : ℝ → X) u)
              (fun j ↦ iteratedDeriv (c.partSize j) (fun y ↦ (y, (ζ : ℝ → X) y)) u) := by
  let pairF : ℝ → ℝ × X := fun y ↦ (y, (ζ : ℝ → X) y)
  have hpair : ContDiff ℝ m pairF := contDiff_id.prodMk hprev
  have hmν_top : (m : WithTop ℕ∞) ≤ d.nu := by
    exact_mod_cast hmν
  have hR : ContDiff ℝ m d.R := d.hR_smooth.of_le hmν_top
  have hG : ContDiff ℝ m (fun z : ℝ × X ↦ (d.R z).2) :=
    (ContinuousLinearMap.contDiff (ContinuousLinearMap.snd ℝ ℝ X)).comp hR
  have hfdb := iteratedDeriv_vcomp_eq_sum_orderedFinpartition
    (g := (fun z : ℝ × X ↦ (d.R z).2)) (f := pairF)
    (i := m) (x := u) hG.contDiffAt hpair.contDiffAt le_rfl
  rw [hfdb]
  have hmem : OrderedFinpartition.atomic m ∈
      (Finset.univ : Finset (OrderedFinpartition m)) := Finset.mem_univ _
  rw [← Finset.add_sum_erase _ _ hmem]
  have hatomic :
      iteratedFDeriv ℝ (OrderedFinpartition.atomic m).length
          (fun z : ℝ × X ↦ (d.R z).2)
          (pairF u)
          (fun j ↦ iteratedDeriv
            ((OrderedFinpartition.atomic m).partSize j)
            pairF u) =
        iteratedFDeriv ℝ m (fun z : ℝ × X ↦ (d.R z).2)
          (pairF u)
          (fun _ : Fin m ↦ iteratedDeriv 1 pairF u) := by
    have htuple :
        (fun j : Fin (OrderedFinpartition.atomic m).length ↦
          iteratedDeriv ((OrderedFinpartition.atomic m).partSize j) pairF u) =
            (fun _ : Fin (OrderedFinpartition.atomic m).length ↦
              iteratedDeriv 1 pairF u) := by
      funext j
      simp [OrderedFinpartition.atomic, iteratedDeriv_one]
    have hlen : (OrderedFinpartition.atomic m).length = m := by
      simp [OrderedFinpartition.atomic]
    rw [htuple, hlen]
  rw [hatomic]
  dsimp only [pairF]
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext c
  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, and_true, true_and,
    ne_eq, orderedFinpartition_length_eq_iff_atomic]

/-- If `m + 1 ≤ d.nu` and the graph is `C^(m+1)`, the order-`m` derivative of the
fiber remainder at `u` splits into the all-singleton summand and the sum over
partitions of length different from `m`. The all-singleton summand evaluates the
outer order-`m` derivative on the repeated first derivative of the graph curve. -/
theorem iteratedDeriv_fiber_remainder_atomic_split
    (d : MetricGraphTransformData X)
    (ζ : SmallLipschitzGraph X d.radius d.slope)
    (m : ℕ) (hmν1 : m + 1 ≤ d.nu) (hprev1 : ContDiff ℝ (m + 1) (ζ : ℝ → X)) (u : ℝ) :
    iteratedDeriv m
      ((fun z : ℝ × X ↦ (d.R z).2) ∘ (fun y : ℝ ↦ (y, (ζ : ℝ → X) y))) u
      = iteratedFDeriv ℝ m (fun z : ℝ × X ↦ (d.R z).2) (u, (ζ : ℝ → X) u)
          (fun _ : Fin m ↦
            iteratedDeriv 1 (fun y : ℝ ↦ (y, (ζ : ℝ → X) y)) u)
        + ∑ c ∈ (Finset.univ.filter (fun c : OrderedFinpartition m ↦ c.length ≠ m)),
            iteratedFDeriv ℝ c.length (fun z : ℝ × X ↦ (d.R z).2)
              (u, (ζ : ℝ → X) u)
              (fun j ↦ iteratedDeriv (c.partSize j) (fun y ↦ (y, (ζ : ℝ → X) y)) u) := by
  have hmν : m ≤ d.nu := (Nat.le_succ m).trans hmν1
  have hm_le : (m : WithTop ℕ∞) ≤ (m + 1 : WithTop ℕ∞) := by
    exact_mod_cast Nat.le_succ m
  have hprev : ContDiff ℝ m (ζ : ℝ → X) := hprev1.of_le hm_le
  exact iteratedDeriv_fiber_remainder_atomic_split_of_contDiff d ζ m hmν hprev u
/-- If `m + 1 ≤ d.nu` and the graph is `C^(m+1)`, the Faà di Bruno split at zero
is the outer order-`m` derivative at `(0, ζ 0)` applied to the repeated first
derivative of the graph curve at zero, plus the complementary sum at zero. -/
theorem iteratedDeriv_fiber_remainder_atomic_at_origin
    (d : MetricGraphTransformData X)
    (ζ : SmallLipschitzGraph X d.radius d.slope)
    (m : ℕ) (hmν1 : m + 1 ≤ d.nu) (hprev1 : ContDiff ℝ (m + 1) (ζ : ℝ → X)) :
    iteratedDeriv m (fun y ↦ (d.R (y, (ζ : ℝ → X) y)).2) 0
      = iteratedFDeriv ℝ m (fun z : ℝ × X ↦ (d.R z).2)
          (0, (ζ : ℝ → X) 0)
          (fun _ : Fin m ↦
            iteratedDeriv 1 (fun y : ℝ ↦ (y, (ζ : ℝ → X) y)) 0)
        + ∑ c ∈ (Finset.univ.filter (fun c : OrderedFinpartition m ↦ c.length ≠ m)),
            iteratedFDeriv ℝ c.length (fun z : ℝ × X ↦ (d.R z).2)
              (0, (ζ : ℝ → X) 0)
              (fun j ↦ iteratedDeriv (c.partSize j)
                (fun y : ℝ ↦ (y, (ζ : ℝ → X) y)) 0) := by
  exact iteratedDeriv_fiber_remainder_atomic_split d ζ m hmν1 hprev1 0

/-- At a point where the graph is differentiable, the first derivative of the fiber
remainder is the projected Fréchet derivative on the center vector `(1, 0)` plus
the fiber derivative applied to the graph derivative. -/
theorem deriv_fiber_remainder_eq_first_slot_add_fiber
    (d : MetricGraphTransformData X)
    (ζ : SmallLipschitzGraph X d.radius d.slope) (u : ℝ)
    (hζ : DifferentiableAt ℝ (ζ : ℝ → X) u) :
    deriv (fun y : ℝ ↦ (d.R (y, (ζ : ℝ → X) y)).2) u =
      (fderiv ℝ (fun z : ℝ × X ↦ (d.R z).2) (u, (ζ : ℝ → X) u)) (1, 0) +
        derivFiber d ζ u (deriv (ζ : ℝ → X) u) := by
  have hsplit := fiber_atomic_isolate_one d ζ u hζ
  rw [iteratedFDeriv_one_apply] at hsplit
  simp only [iteratedDeriv_one] at hsplit
  have htwo : 0 < (2 : ℕ) := Nat.zero_lt_succ 1
  have hnu_pos : 0 < d.nu := lt_of_lt_of_le htwo d.hnu
  have hnu_ne_nat : d.nu ≠ 0 := Nat.ne_of_gt hnu_pos
  have hnu : (d.nu : WithTop ℕ∞) ≠ 0 := by
    exact_mod_cast hnu_ne_nat
  have hRdiff : DifferentiableAt ℝ d.R (u, (ζ : ℝ → X) u) :=
    d.hR_smooth.contDiffAt.differentiableAt hnu
  have hGderiv : fderiv ℝ (fun z : ℝ × X ↦ (d.R z).2) (u, (ζ : ℝ → X) u) =
      (ContinuousLinearMap.snd ℝ ℝ X).comp (fderiv ℝ d.R (u, (ζ : ℝ → X) u)) := by
    have h := fderiv_comp (x := (u, (ζ : ℝ → X) u))
      (f := d.R) (g := (Prod.snd : (ℝ × X) → X))
      (ContinuousLinearMap.snd ℝ ℝ X).differentiableAt hRdiff
    simpa only [Function.comp_def, fderiv_snd] using h
  have hpair : HasFDerivAt (fun y : ℝ ↦ (y, (ζ : ℝ → X) y))
      ((1 : ℝ →L[ℝ] ℝ).prod (fderiv ℝ (ζ : ℝ → X) u)) u := by
    exact (hasFDerivAt_id u).prodMk hζ.hasFDerivAt
  have hpair_diff : DifferentiableAt ℝ (fun y : ℝ ↦ (y, (ζ : ℝ → X) y)) u :=
    hpair.differentiableAt
  have hG_eq : (fun z : ℝ × X ↦ (d.R z).2) =
      (Prod.snd : (ℝ × X) → X) ∘ d.R := by
    rfl
  have hGdiff : DifferentiableAt ℝ (fun z : ℝ × X ↦ (d.R z).2)
      (u, (ζ : ℝ → X) u) := by
    rw [hG_eq]
    exact (ContinuousLinearMap.snd ℝ ℝ X).differentiableAt.comp _ hRdiff
  have hcomp_fderiv := fderiv_comp (x := u)
      (f := fun y : ℝ ↦ (y, (ζ : ℝ → X) y))
      (g := fun z : ℝ × X ↦ (d.R z).2) hGdiff hpair_diff
  have hcomp_eq : (fun y : ℝ ↦ (d.R (y, (ζ : ℝ → X) y)).2) =
      (fun z : ℝ × X ↦ (d.R z).2) ∘
        (fun y : ℝ ↦ (y, (ζ : ℝ → X) y)) := by
    rfl
  have hderiv : deriv (fun y : ℝ ↦ (d.R (y, (ζ : ℝ → X) y)).2) u =
      (fderiv ℝ (fun z : ℝ × X ↦ (d.R z).2) (u, (ζ : ℝ → X) u))
        (deriv (fun y : ℝ ↦ (y, (ζ : ℝ → X) y)) u) := by
    rw [hcomp_eq]
    change (fderiv ℝ ((fun z : ℝ × X ↦ (d.R z).2) ∘
      (fun y : ℝ ↦ (y, (ζ : ℝ → X) y))) u) 1 = _
    rw [hcomp_fderiv]
    rfl
  rw [hderiv]
  exact hsplit

/-- If the graph is differentiable at zero and the Fréchet derivative of `d.R` at
`(0, 0)` is `LocalCutoff.centerStable d.L`, the first derivative of the fiber
remainder at zero is the fiber derivative applied to the graph derivative at zero. -/
theorem deriv_fiber_remainder_at_origin_eq_fiber
    (d : MetricGraphTransformData X)
    (ζ : SmallLipschitzGraph X d.radius d.slope)
    (hζ : DifferentiableAt ℝ (ζ : ℝ → X) 0)
    (hR_deriv : HasFDerivAt d.R (LocalCutoff.centerStable d.L) (0, 0)) :
    deriv (fun y : ℝ ↦ (d.R (y, (ζ : ℝ → X) y)).2) 0 =
      derivFiber d ζ 0 (deriv (ζ : ℝ → X) 0) := by
  have hsplit := deriv_fiber_remainder_eq_first_slot_add_fiber d ζ 0 hζ
  have hζ0 : (ζ : ℝ → X) 0 = 0 := SmallLipschitzGraph.zero_apply ζ
  have hfderiv : fderiv ℝ d.R (0, (ζ : ℝ → X) 0) =
      LocalCutoff.centerStable d.L := by
    rw [hζ0]
    exact hR_deriv.fderiv
  have hGderiv : fderiv ℝ (fun z : ℝ × X ↦ (d.R z).2) (0, (ζ : ℝ → X) 0) =
      (ContinuousLinearMap.snd ℝ ℝ X).comp (fderiv ℝ d.R (0, (ζ : ℝ → X) 0)) := by
    have hnu : (d.nu : WithTop ℕ∞) ≠ 0 := by
      have htwo : 0 < (2 : ℕ) := Nat.zero_lt_succ 1
      exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le htwo d.hnu))
    have hRdiff : DifferentiableAt ℝ d.R (0, (ζ : ℝ → X) 0) := by
      rw [hζ0]
      exact hR_deriv.differentiableAt
    have h := fderiv_comp (x := (0, (ζ : ℝ → X) 0))
      (f := d.R) (g := (Prod.snd : (ℝ × X) → X))
      (ContinuousLinearMap.snd ℝ ℝ X).differentiableAt hRdiff
    simpa only [Function.comp_def, fderiv_snd] using h
  have hslot :
      (fderiv ℝ (fun z : ℝ × X ↦ (d.R z).2) (0, (ζ : ℝ → X) 0)) (1, 0) = 0 := by
    rw [hGderiv, hfderiv]
    simp only [ContinuousLinearMap.comp_apply, LocalCutoff.centerStable_apply,
      ContinuousLinearMap.coe_snd', map_zero]
  rw [hslot, zero_add] at hsplit
  exact hsplit

/-- If `m ≤ d.nu` and the graph is `C^m`, the sum over non-atomic ordered
finpartitions is continuous. Each summand evaluates a continuous outer derivative
of order `c.length < m` on a continuously varying tuple of graph-curve derivatives
of orders `c.partSize j ≤ m`. -/
theorem iteratedDeriv_fiber_remainder_remainder_continuous
    (d : MetricGraphTransformData X)
    (ζ : SmallLipschitzGraph X d.radius d.slope)
    (m : ℕ) (hmν : m ≤ d.nu) (hprev : ContDiff ℝ m (ζ : ℝ → X)) :
    Continuous (fun u ↦ ∑ c ∈ (Finset.univ.filter (fun c : OrderedFinpartition m ↦ c.length ≠ m)),
      iteratedFDeriv ℝ c.length (fun z : ℝ × X ↦ (d.R z).2)
        (u, (ζ : ℝ → X) u)
        (fun j ↦ iteratedDeriv (c.partSize j) (fun y ↦ (y, (ζ : ℝ → X) y)) u)) := by
  have hmν_with_top : (m : WithTop ℕ∞) ≤ d.nu := by exact_mod_cast hmν
  -- The inner pair map `pair` is `Cᵐ`.
  have hpair : ContDiff ℝ m (fun y ↦ (y, (ζ : ℝ → X) y)) := contDiff_id.prodMk hprev
  -- The outer fiber projection `G = Prod.snd ∘ R` is `Cᵐ`.
  have hR : ContDiff ℝ m d.R := d.hR_smooth.of_le hmν_with_top
  have hg : ContDiff ℝ m (fun z : ℝ × X ↦ (d.R z).2) := by
    have houter : ContDiff ℝ m
        ((ContinuousLinearMap.snd ℝ ℝ X) ∘ d.R) :=
      (ContinuousLinearMap.contDiff (ContinuousLinearMap.snd ℝ ℝ X)).comp hR
    have heq :
        ((ContinuousLinearMap.snd ℝ ℝ X) ∘ d.R) =
          (fun z : ℝ × X ↦ (d.R z).2) := by
      funext z
      rfl
    rw [← heq]
    exact houter
  apply continuous_finsetSum
  intro c hc
  -- From the filter membership: `c.length ≠ m`, hence `c.length < m` (since `length ≤ m`).
  rw [Finset.mem_filter] at hc
  have hlt : c.length < m := lt_of_le_of_ne c.length_le hc.2
  -- Continuity of the multilinear jet `u ↦ iteratedFDeriv ℝ c.length g (pair u)`.
  have hjet : Continuous (fun u : ℝ ↦ iteratedFDeriv ℝ c.length
      (fun z : ℝ × X ↦ (d.R z).2) (u, (ζ : ℝ → X) u)) := by
    have hlt_with_top : (c.length : WithTop ℕ∞) ≤ m := by exact_mod_cast hlt.le
    have hcont : Continuous (fun y : ℝ × X ↦ iteratedFDeriv ℝ c.length
        (fun z : ℝ × X ↦ (d.R z).2) y) :=
      hg.continuous_iteratedFDeriv hlt_with_top
    have hpair_continuous : Continuous
        (fun u : ℝ ↦ (u, (ζ : ℝ → X) u)) := by
      exact continuous_id.prodMk hprev.continuous
    exact hcont.comp hpair_continuous
  -- Continuity of the evaluation tuple `u ↦ (fun j ↦ iteratedDeriv (c.partSize j) pair u)`.
  have hvec : Continuous
      (fun u : ℝ ↦ (fun j ↦ iteratedDeriv (c.partSize j)
        (fun y ↦ (y, (ζ : ℝ → X) y)) u)) := by
    apply continuous_pi
    intro j
    have hpart_with_top : (c.partSize j : WithTop ℕ∞) ≤ m := by
      exact_mod_cast c.partSize_le j
    exact hpair.continuous_iteratedDeriv (c.partSize j) hpart_with_top
  -- The evaluation of a continuous multilinear map on a continuously varying vector is continuous.
  exact hjet.eval hvec

/-! ## Exterior vanishing of the fiber remainder

The graph curve of a continuous graph pulls the complement of the closed set
`tsupport d.R` back to an open set. On this set the fiber remainder vanishes
locally, so each iterated derivative vanishes there as well. For a compactly
supported graph and a compactly supported remainder, these vanishing properties
localize the graph and fiber terms to the union of the graph support and the
preimage of the remainder support under the graph curve. The graph curve has
first coordinate `u`, so the latter preimage is closed and bounded.
-/

/-- For a continuous graph, if `(u, ζ u)` lies outside `tsupport d.R`, the fiber
remainder agrees with zero on a neighbourhood of `u`. -/
theorem fiber_remainder_eventuallyEq_zero_of_pair_notMem_tsupport
    (d : MetricGraphTransformData X)
    (ζ : SmallLipschitzGraph X d.radius d.slope)
    (hprev : Continuous (ζ : ℝ → X))
    {u : ℝ} (hu : (u, (ζ : ℝ → X) u) ∉ tsupport d.R) :
    (fun y : ℝ ↦ (d.R (y, (ζ : ℝ → X) y)).2) =ᶠ[nhds u] (fun _ : ℝ ↦ (0 : X)) := by
  have hpair_cont : Continuous (fun y : ℝ ↦ (y, (ζ : ℝ → X) y)) :=
    continuous_id.prodMk hprev
  have hopen : IsOpen ((tsupport d.R)ᶜ) := (isClosed_tsupport _).isOpen_compl
  have hpre_open : IsOpen ((fun y : ℝ ↦ (y, (ζ : ℝ → X) y)) ⁻¹' (tsupport d.R)ᶜ) :=
    hopen.preimage hpair_cont
  have hmem : u ∈ (fun y : ℝ ↦ (y, (ζ : ℝ → X) y)) ⁻¹' (tsupport d.R)ᶜ := hu
  filter_upwards [hpre_open.mem_nhds hmem] with y hy
  have hRzero : d.R (y, (ζ : ℝ → X) y) = 0 :=
    image_eq_zero_of_notMem_tsupport (by simpa using hy)
  simp only [hRzero, Prod.snd_zero]

/-- For a continuous graph, if `(u, ζ u)` lies outside `tsupport d.R`, the
iterated derivative of the fiber remainder at `u` vanishes at every natural order. -/
theorem iteratedDeriv_fiber_remainder_eq_zero_of_pair_notMem_tsupport
    (d : MetricGraphTransformData X)
    (ζ : SmallLipschitzGraph X d.radius d.slope)
    (hprev : Continuous (ζ : ℝ → X))
    (m : ℕ) {u : ℝ} (hu : (u, (ζ : ℝ → X) u) ∉ tsupport d.R) :
    iteratedDeriv m (fun y : ℝ ↦ (d.R (y, (ζ : ℝ → X) y)).2) u = 0 := by
  have hzero := fiber_remainder_eventuallyEq_zero_of_pair_notMem_tsupport d ζ hprev hu
  have hiter := hzero.iteratedDeriv_eq m
  rw [hiter, iteratedDeriv_fun_const_zero]

end LocalInvariantGraph
