/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.StrongDualSubdifferential
public import ReasLib.Analysis.Convex.SubdifferentialExistence
public import ReasLib.Analysis.Convex.Lipschitz
public import ReasLib.Analysis.Convex.SubgradientNormBound
public import ReasLib.Analysis.Normed.Dual
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith

/-!
# Bounded subdifferentials and Lipschitz estimates

Lipschitz bounds on the real values of an extended-real function give norm bounds
for its continuous-dual subgradients. For convex functions with finite values on
their effective domains in finite-dimensional spaces, the norm bound and the
Lipschitz bound are equivalent on open subsets of the domain.

The subdifferential is bounded at each interior point of the effective domain,
and a single bound works for all subgradients over a compact subset of the
interior.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 3 and Chapter 8.
-/

@[expose] public section

universe u

open Bornology

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (f : E → EReal)

/-- A Lipschitz bound on the closure of an open subset of the effective-domain interior
bounds every continuous-dual subgradient on that open set by the same constant, provided the
function excludes bottom on its effective domain. -/
lemma strongDualSubdifferential_subset_closedBall_of_lipschitzOnWith_closure
    (h_ne_bot : ∀ y ∈ effective_domain f, f y ≠ ⊥) {U : Set E}
    (hU_open : IsOpen U) (hU_closure_subset : closure U ⊆ interior (effective_domain f))
    {L : NNReal} (hLip : LipschitzOnWith L (fun y ↦ (f y).toReal) (closure U)) :
    ∀ ⦃x : E⦄, x ∈ U → ∂ₛ f(x) ⊆ Metric.closedBall (0 : StrongDual ℝ E) L := by
  intro x hx g hg
  have hx_closure : x ∈ closure U := subset_closure hx
  have hx_int : x ∈ interior (effective_domain f) := hU_closure_subset hx_closure
  have hx_dom : x ∈ effective_domain f := interior_subset hx_int
  have hx_ne_bot : f x ≠ ⊥ := h_ne_bot x hx_dom
  have hx_ne_top : f x ≠ ⊤ := ne_of_lt hx_dom
  have hg_sub : (g : Module.Dual ℝ E) ∈ ∂ f(x) := by
    simpa using hg
  rw [Metric.mem_closedBall, dist_eq_norm]
  rw [ContinuousLinearMap.opNorm_le_iff]
  · intro u
    -- Bound the evaluation of `g` in one direction using a short segment that stays in `U`.
    have hupper : ∀ v : E, g v ≤ (L : ℝ) * ‖v‖ := by
      intro v
      by_cases hv : v = 0
      · simp [hv]
      · rcases Metric.mem_nhds_iff.1 (hU_open.mem_nhds hx) with ⟨ε, hε, hεU⟩
        let t : ℝ := ε / (‖v‖ + 1)
        have ht_pos : 0 < t := by
          dsimp [t]
          positivity
        have ht_nonneg : 0 ≤ t := ht_pos.le
        have htv : t * ‖v‖ < ε := by
          have hmul_lt : t * ‖v‖ < t * (‖v‖ + 1) := by
            nlinarith [ht_pos]
          have hmul_eq : t * (‖v‖ + 1) = ε := by
            dsimp [t]
            field_simp
          exact hmul_lt.trans_eq hmul_eq
        have hnorm_tv : ‖t • v‖ < ε := by
          simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_nonneg] using htv
        have hxt_mem : x + t • v ∈ U := by
          apply hεU
          simpa [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg, add_assoc] using hnorm_tv
        have hxt_closure : x + t • v ∈ closure U := subset_closure hxt_mem
        have hxt_int : x + t • v ∈ interior (effective_domain f) := hU_closure_subset hxt_closure
        have hxt_dom : x + t • v ∈ effective_domain f := interior_subset hxt_int
        have hxt_ne_bot : f (x + t • v) ≠ ⊥ := h_ne_bot _ hxt_dom
        have hxt_ne_top : f (x + t • v) ≠ ⊤ := ne_of_lt hxt_dom
        have hsub :
            f x + (g ((x + t • v) - x) : EReal) ≤ f (x + t • v) := by
          simpa [ge_iff_le] using (mem_subdifferential.mp hg_sub).2 (x + t • v)
        have hfx_eq : f x = (((f x).toReal : ℝ) : EReal) :=
          (EReal.coe_toReal hx_ne_top hx_ne_bot).symm
        have hxt_eq : f (x + t • v) = ((((f (x + t • v)).toReal : ℝ) : EReal)) :=
          (EReal.coe_toReal hxt_ne_top hxt_ne_bot).symm
        have hsub_ereal :
            (((f x).toReal : ℝ) : EReal) + (((t * g v : ℝ) : EReal)) ≤
              (((f (x + t • v)).toReal : ℝ) : EReal) := by
          calc
            (((f x).toReal : ℝ) : EReal) + (((t * g v : ℝ) : EReal)) =
                f x + (g ((x + t • v) - x) : EReal) := by
                  rw [hfx_eq, EReal.toReal_coe]
                  simp [sub_eq_add_neg, add_left_comm, add_comm, smul_eq_mul]
            _ ≤ f (x + t • v) := hsub
            _ = (((f (x + t • v)).toReal : ℝ) : EReal) := hxt_eq
        have hsub_real : (f x).toReal + t * g v ≤ (f (x + t • v)).toReal := by
          exact_mod_cast hsub_ereal
        have hLip_le :
            (f (x + t • v)).toReal ≤ (f x).toReal + (L : ℝ) * dist (x + t • v) x := by
          exact (LipschitzOnWith.iff_le_add_mul.mp hLip) _ hxt_closure _ hx_closure
        have hdist_eq : dist (x + t • v) x = t * ‖v‖ := by
          calc
            dist (x + t • v) x = ‖t • v‖ := by
              simp [dist_eq_norm, sub_eq_add_neg, add_assoc]
            _ = t * ‖v‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_nonneg]
        have hscaled : t * g v ≤ t * ((L : ℝ) * ‖v‖) := by
          have hdist_le : t * g v ≤ (L : ℝ) * dist (x + t • v) x := by
            linarith
          calc
            t * g v ≤ (L : ℝ) * dist (x + t • v) x := hdist_le
            _ = t * ((L : ℝ) * ‖v‖) := by
              rw [hdist_eq]
              ring
        nlinarith [hscaled, ht_pos]
    -- Apply the one-sided estimate to `u` and `-u` to control the absolute value.
    have hupper_neg : g (-u) ≤ (L : ℝ) * ‖u‖ := by
      simpa [norm_neg] using hupper (-u)
    have hlower : -((L : ℝ) * ‖u‖) ≤ g u := by
      have hneg : -g u ≤ (L : ℝ) * ‖u‖ := by
        simpa using hupper_neg
      linarith
    have habs : |g u| ≤ (L : ℝ) * ‖u‖ := abs_le.2 ⟨hlower, hupper u⟩
    simpa [Real.norm_eq_abs] using habs
  · exact_mod_cast L.2

end

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A Lipschitz bound on a positive-radius closed ball contained in the effective domain
bounds every continuous-dual subgradient at its center by the same constant, provided the
function excludes bottom on its effective domain. -/
lemma mem_closedBall_of_mem_strongDualSubdifferential_of_lipschitzOnWith
    (f : E → EReal) (x : E) (h_ne_bot : ∀ y ∈ effective_domain f, f y ≠ ⊥)
    {r : ℝ} (hr_pos : 0 < r) {L : NNReal}
    (hdom : Metric.closedBall x r ⊆ effective_domain f)
    (hLip : LipschitzOnWith L (fun y ↦ (f y).toReal) (Metric.closedBall x r))
    {g : StrongDual ℝ E} (hg : g ∈ ∂ₛf(x)) :
    g ∈ Metric.closedBall (0 : StrongDual ℝ E) L := by
  let g₀ : Module.Dual ℝ E := (g : Module.Dual ℝ E)
  have hx_ball : x ∈ Metric.closedBall x r := by
    simp [Metric.mem_closedBall, hr_pos.le]
  have hx_dom : x ∈ effective_domain f := hdom hx_ball
  obtain ⟨u, hu_norm, hu_dual⟩ := exists_dualNorm_eq_apply g₀
  let y : E := x + r • u
  have hy_sub : y - x = r • u := by
    simp [y, sub_eq_add_neg, add_assoc]
  have hy_ball : y ∈ Metric.closedBall x r := by
    rw [Metric.mem_closedBall]
    calc
      dist y x = ‖r • u‖ := by
        simp [y, dist_eq_norm, sub_eq_add_neg, add_assoc]
      _ = |r| * ‖u‖ := norm_smul _ _
      _ ≤ |r| * 1 := by
        gcongr
      _ = r := by
        rw [abs_of_nonneg hr_pos.le, mul_one]
  have hy_dom : y ∈ effective_domain f := hdom hy_ball
  have hg_owner : g₀ ∈ ∂ f(x) := by
    simpa using hg
  have hsub_real :
      g₀ (y - x) ≤ (f y).toReal - (f x).toReal :=
    subgradient_eval_le_toReal_sub f x y h_ne_bot hx_dom hy_dom hg_owner
  have hLip_real :
      |(f y).toReal - (f x).toReal| ≤ (L : ℝ) * r := by
    calc
      |(f y).toReal - (f x).toReal| ≤ (L : ℝ) * dist y x :=
        by simpa [Real.dist_eq] using hLip.dist_le_mul y hy_ball x hx_ball
      _ ≤ (L : ℝ) * r := by
        gcongr
        have hy_dist : dist y x ≤ r := by
          simpa [Metric.mem_closedBall] using hy_ball
        exact hy_dist
  have hdual_nonneg : 0 ≤ dualNorm g₀ := by
    rw [dualNorm_eq_toContinuousLinearMap_norm]
    exact norm_nonneg _
  have hscaled_dual :
      r * dualNorm g₀ ≤ (L : ℝ) * r := by
    calc
      r * dualNorm g₀ = g₀ (y - x) := by
        rw [hy_sub, map_smul, hu_dual, smul_eq_mul]
      _ ≤ (f y).toReal - (f x).toReal := hsub_real
      _ ≤ |(f y).toReal - (f x).toReal| := le_abs_self _
      _ ≤ (L : ℝ) * r := hLip_real
  have hdual_le : dualNorm g₀ ≤ (L : ℝ) := by
    nlinarith [hscaled_dual, hr_pos]
  -- The closed-ball conclusion is exactly the dual-norm bound after rewriting the bridge norm.
  rw [Metric.mem_closedBall, dist_eq_norm]
  simpa [g₀, dualNorm_coeStrongDual_eq_norm] using hdual_le

/-- The continuous-dual subdifferential of a convex extended-real-valued function on a
finite-dimensional real normed space is bounded at every interior point of its effective domain
if the function excludes bottom on that domain. -/
theorem subdifferential_bounded_at_interior_point
    (f : E → EReal) (x : E) (h_ne_bot : ∀ y ∈ effective_domain f, f y ≠ ⊥)
    (hconvex : is_convex_function f) (hx : x ∈ interior (effective_domain f)) :
    IsBounded (∂ₛ f(x)) := by
  obtain ⟨r, hr_pos, L, hclosed_subset, hLip⟩ :=
    exists_closedBall_lipschitzOnWith_toReal_of_mem_interior f x hconvex h_ne_bot hx
  have hdom : Metric.closedBall x r ⊆ effective_domain f := by
    intro y hy
    exact interior_subset (hclosed_subset hy)
  have hsubset : ∂ₛ f(x) ⊆ Metric.closedBall (0 : StrongDual ℝ E) L := by
    intro g hg
    -- Apply the quantitative helper to each strong-dual subgradient on the chosen closed ball.
    exact
      mem_closedBall_of_mem_strongDualSubdifferential_of_lipschitzOnWith
        f x h_ne_bot hr_pos hdom hLip hg
  exact Metric.isBounded_closedBall.subset hsubset

/-- The continuous-dual subdifferential of a convex extended-real-valued function on a
finite-dimensional real normed space is contained in some closed ball centered at zero at every
interior point of its effective domain if the function excludes bottom on that domain. -/
theorem strongDualSubdifferential_subset_closedBall_at_interior_point
    (f : E → EReal) (x : E) (h_ne_bot : ∀ y ∈ effective_domain f, f y ≠ ⊥)
    (hconvex : is_convex_function f) (hx : x ∈ interior (effective_domain f)) :
    ∃ R : ℝ, ∂ₛ f(x) ⊆ Metric.closedBall (0 : StrongDual ℝ E) R :=
  (subdifferential_bounded_at_interior_point f x h_ne_bot hconvex hx).subset_closedBall
    (0 : StrongDual ℝ E)

section

open Metric

variable (f : E → EReal) (X : Set E) (L : NNReal)

omit [FiniteDimensional ℝ E] in
/-- Bounding every continuous-dual subgradient at a point by a nonnegative constant is
equivalent to containment of the subdifferential in the closed ball of that radius about zero. -/
lemma strongDualSubdifferential_subset_closedBall_iff_norm_le {x : E} :
    ∂ₛf(x) ⊆ closedBall (0 : StrongDual ℝ E) L ↔
      ∀ ⦃g : StrongDual ℝ E⦄, g ∈ ∂ₛf(x) → ‖g‖ ≤ L := by
  constructor
  · intro h g hg
    simpa [Metric.mem_closedBall, dist_eq_norm] using h hg
  · intro h g hg
    simpa [Metric.mem_closedBall, dist_eq_norm] using h hg

/-- A convex extended-real-valued function that excludes bottom on its effective domain has
an `L`-Lipschitz real-valued restriction on any subset of the domain interior where all
continuous-dual subgradients have norm at most `L`. -/
theorem lipschitzOnWith_toReal_of_subdifferential_norm_le_on
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥) (hf_convex : is_convex_function f)
    (hX_subset : X ⊆ interior (effective_domain f))
    (hbound : ∀ ⦃x : E⦄ ⦃g : StrongDual ℝ E⦄,
      x ∈ X → g ∈ ∂ₛf(x) → ‖g‖ ≤ L) :
    LipschitzOnWith L (fun x ↦ (f x).toReal) X := by
  refine LipschitzOnWith.of_le_add_mul L fun x hx y hy ↦ ?_
  have hx_int : x ∈ interior (effective_domain f) := hX_subset hx
  have hx_dom : x ∈ effective_domain f := interior_subset hx_int
  have hy_dom : y ∈ effective_domain f := interior_subset (hX_subset hy)
  rcases subdifferential_nonempty_at_interior_point f x hf_convex hx_int with ⟨g₀, hg₀⟩
  let g : StrongDual ℝ E := LinearMap.toContinuousLinearMap g₀
  have hg : g ∈ ∂ₛf(x) := by
    simpa [g] using hg₀
  have hsub : g (y - x) ≤ (f y).toReal - (f x).toReal := by
    simpa [g] using
      subgradient_eval_le_toReal_sub f x y h_ne_bot hx_dom hy_dom hg₀
  have hsub' : (f x).toReal - (f y).toReal ≤ g (x - y) := by
    have hneg := neg_le_neg hsub
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc, map_neg] using hneg
  have hpair : g (x - y) ≤ (L : ℝ) * dist x y := by
    calc
      g (x - y) ≤ |g (x - y)| := le_abs_self _
      _ = ‖g (x - y)‖ := by rw [Real.norm_eq_abs]
      _ ≤ ‖g‖ * ‖x - y‖ := ContinuousLinearMap.le_opNorm g (x - y)
      _ ≤ (L : ℝ) * dist x y := by
        simpa [dist_eq_norm] using
          mul_le_mul_of_nonneg_right (hbound hx hg) (norm_nonneg _)
  exact sub_le_iff_le_add'.1 (le_trans hsub' hpair)

/-- An `L`-Lipschitz real-valued restriction on an open subset of the effective domain bounds
every continuous-dual subgradient there by `L`, provided the function excludes bottom on its
effective domain. -/
lemma strongDualSubdifferential_subset_closedBall_of_lipschitzOnWith_open
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥) (hX_open : IsOpen X)
    (hX_subset : X ⊆ effective_domain f)
    (hLip : LipschitzOnWith L (fun z ↦ (f z).toReal) X) :
    ∀ ⦃x : E⦄, x ∈ X → ∂ₛf(x) ⊆ closedBall (0 : StrongDual ℝ E) L := by
  intro x hx g hg
  rcases Metric.mem_nhds_iff.1 (hX_open.mem_nhds hx) with ⟨ε, hε_pos, hball_subset⟩
  have hclosed_subset : Metric.closedBall x (ε / 2) ⊆ X := by
    intro y hy
    exact hball_subset <| Metric.closedBall_subset_ball (half_lt_self hε_pos) hy
  have hdom : Metric.closedBall x (ε / 2) ⊆ effective_domain f := by
    intro y hy
    exact hX_subset (hclosed_subset hy)
  have hLip_closed :
      LipschitzOnWith L (fun z ↦ (f z).toReal) (Metric.closedBall x (ε / 2)) :=
    hLip.mono hclosed_subset
  exact
    mem_closedBall_of_mem_strongDualSubdifferential_of_lipschitzOnWith
      f x h_ne_bot (half_pos hε_pos) hdom hLip_closed hg

/-- For a convex extended-real-valued function excluding bottom on its effective domain, its
real-valued restriction to an open subset of that domain is `L`-Lipschitz if and only if every
continuous-dual subgradient there has norm at most `L`. -/
theorem lipschitzOnWith_toReal_iff_subdifferential_norm_le_on_of_isOpen
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥) (hf_convex : is_convex_function f)
    (hX_open : IsOpen X) (hX_subset : X ⊆ effective_domain f) :
    LipschitzOnWith L (fun x ↦ (f x).toReal) X ↔
      ∀ ⦃x : E⦄ ⦃g : StrongDual ℝ E⦄,
        x ∈ X → g ∈ ∂ₛf(x) → ‖g‖ ≤ L := by
  constructor
  · intro hLip x g hx hg
    have hclosed :
        ∂ₛf(x) ⊆ closedBall (0 : StrongDual ℝ E) L :=
      strongDualSubdifferential_subset_closedBall_of_lipschitzOnWith_open
        (f := f) (X := X) (L := L) h_ne_bot hX_open hX_subset hLip hx
    exact
      (strongDualSubdifferential_subset_closedBall_iff_norm_le
        (f := f) (L := L) (x := x)).1 hclosed hg
  · intro hbound
    have hX_interior : X ⊆ interior (effective_domain f) := by
      intro x hx
      exact mem_interior_iff_mem_nhds.2 <|
        Filter.mem_of_superset (hX_open.mem_nhds hx) hX_subset
    exact
      lipschitzOnWith_toReal_of_subdifferential_norm_le_on
        (f := f) (X := X) (L := L) h_ne_bot hf_convex hX_interior hbound

end

section

variable (f : E → EReal) (X : Set E)

/-- The union of the continuous-dual subdifferentials of a convex extended-real-valued
function on a finite-dimensional real normed space over a compact subset of the effective-domain
interior is bounded, provided the function excludes bottom on its effective domain. -/
theorem subdifferential_biUnion_isBounded_of_isCompact_subset_interior
    (h_ne_bot : ∀ y ∈ effective_domain f, f y ≠ ⊥) (hconvex : is_convex_function f)
    (hX_compact : IsCompact X) (hX_subset : X ⊆ interior (effective_domain f)) :
    IsBounded (⋃ x ∈ X, ∂ₛ f(x)) := by
  -- Thicken `X` to one open neighborhood with compact closure still inside `interior (dom(f))`.
  obtain ⟨U, hU_open, hX_subsetU, hU_closure_subset, hU_closure_compact⟩ :=
    exists_open_between_and_isCompact_closure hX_compact isOpen_interior hX_subset
  have hconvex_toReal :
      ConvexOn ℝ (effective_domain f) (fun x ↦ (f x).toReal) :=
    convexOn_toReal_of_is_convex_function hconvex h_ne_bot
  have hloc :
      LocallyLipschitzOn (interior (effective_domain f)) (fun x ↦ (f x).toReal) :=
    hconvex_toReal.locallyLipschitzOn_interior
  obtain ⟨L, hLip⟩ :=
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hU_closure_compact
      (hloc.mono hU_closure_subset)
  -- The Lipschitz control on `closure U` gives one closed ball containing every subgradient above
  -- `X`, so the whole biunion is bounded.
  refine (Metric.isBounded_iff_subset_closedBall (0 : StrongDual ℝ E)).2 ⟨L, ?_⟩
  intro g hg
  rcases Set.mem_iUnion.1 hg with ⟨x, hxg⟩
  rcases Set.mem_iUnion.1 hxg with ⟨hxX, hgx⟩
  exact
    strongDualSubdifferential_subset_closedBall_of_lipschitzOnWith_closure
      (f := f) h_ne_bot hU_open hU_closure_subset hLip (hX_subsetU hxX) hgx


section

open Metric

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A compact subset of the interior of the effective domain has a closed-ball bound for the union of all strong-dual subdifferentials. -/
lemma subgradient_biUnion_subset_closedBall_of_isCompact
    (f : E → EReal) (C : Set E) (hf_proper : IsProperExtendedRealFunction f)
    (hf_convex : is_convex_function f) (hC_compact : IsCompact C)
    (hC_subset : C ⊆ interior (effective_domain f)) :
    ∃ R : ℝ,
      (⋃ x ∈ C, strongDualSubdifferential f x) ⊆ closedBall (0 : StrongDual ℝ E) R := by
  have hYbounded :=
    subdifferential_biUnion_isBounded_of_isCompact_subset_interior
      (f := f) (X := C) (fun x _ ↦ hf_proper.ne_bot x) hf_convex hC_compact hC_subset
  exact hYbounded.subset_closedBall (0 : StrongDual ℝ E)

omit [FiniteDimensional ℝ E] in
/-- A closed-ball bound on a union of strong-dual subdifferentials yields a pointwise norm bound. -/
lemma norm_le_of_mem_subgradient_biUnion_closedBall
    (f : E → EReal) (C : Set E) {R : ℝ}
    (hR : (⋃ x ∈ C, strongDualSubdifferential f x) ⊆ closedBall (0 : StrongDual ℝ E) R) :
    ∀ ⦃x : E⦄ ⦃g : StrongDual ℝ E⦄,
      x ∈ C → g ∈ strongDualSubdifferential f x → ‖g‖ ≤ max R 1 := by
  intro x g hx hg
  have hg_union : g ∈ ⋃ x ∈ C, strongDualSubdifferential f x := by
    simp only [Set.mem_iUnion]
    exact ⟨x, hx, hg⟩
  have hg_ball : g ∈ closedBall (0 : StrongDual ℝ E) R := hR hg_union
  have hnorm : ‖g‖ ≤ R := by
    simpa [mem_closedBall_iff_norm''] using hg_ball
  exact hnorm.trans (le_max_left R 1)

/-- Proper convex functions with a subgradient norm package are Lipschitz on the corresponding set after taking real parts. -/
theorem lipschitzOnWith_toReal_of_subgradientNormBoundOn
    (f : E → EReal) (C : Set E) (hf_proper : IsProperExtendedRealFunction f)
    (hf_convex : is_convex_function f)
    (hC_subset : C ⊆ interior (effective_domain f))
    (hbound : SubgradientNormBoundOn f C) :
    LipschitzOnWith (Real.toNNReal hbound.L_f) (fun x ↦ (f x).toReal) C := by
  refine lipschitzOnWith_toReal_of_subdifferential_norm_le_on
      f C (Real.toNNReal hbound.L_f) (fun x _ ↦ hf_proper.ne_bot x) hf_convex hC_subset ?_
  intro x g hx hg
  simpa [Real.toNNReal_of_nonneg hbound.L_f_pos.le] using hbound.norm_le hx hg

/-- A compact subset of the interior of the effective domain admits a strictly positive uniform bound on all strong-dual subgradient norms. -/
theorem exists_pos_subgradient_norm_bound_of_isCompact_subset_interior
    (f : E → EReal) (C : Set E) (hf_proper : IsProperExtendedRealFunction f)
    (hf_convex : is_convex_function f) (hC_compact : IsCompact C)
    (hC_subset : C ⊆ interior (effective_domain f)) :
    ∃ L_f : ℝ, 0 < L_f ∧
      ∀ ⦃x : E⦄ ⦃g : StrongDual ℝ E⦄,
        x ∈ C → g ∈ strongDualSubdifferential f x → ‖g‖ ≤ L_f := by
  rcases subgradient_biUnion_subset_closedBall_of_isCompact
      f C hf_proper hf_convex hC_compact hC_subset with ⟨R, hR⟩
  refine ⟨max R 1, ?_, ?_⟩
  · exact lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  · exact norm_le_of_mem_subgradient_biUnion_closedBall f C hR

end

end
