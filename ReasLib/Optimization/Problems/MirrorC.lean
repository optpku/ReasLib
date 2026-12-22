/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Problems.CompositeMinimizer
public import ReasLib.Analysis.Convex.ConstrainedFunction

/-!
# Mirror-C and mirror descent subproblems

The Mirror-C subproblem minimizes a linear functional plus a convex penalty
and a Bregman potential. Under the intrinsic-interior qualification and
closedness assumptions, it has a unique minimizer in the effective domain
of the penalty and the subdifferential domain of the potential.

The mirror descent subproblem minimizes the linear functional plus the
potential over a closed convex set. The same domain argument applies using
the indicator of the feasible set, and the module relates constrained
minimization to global minimization of the extended-real objective.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 9.
-/

universe u

open scoped Pointwise

@[expose] public section

namespace MirrorC

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {g ω : E → EReal} {σ : ℝ}

/-- Adding the finite linear perturbation `x ↦ ((a x : ℝ) : EReal)`
does not change the effective domain of `g`. -/
theorem effective_domain_add_toEReal_linear
    (a : StrongDual ℝ E) (g : E → EReal) :
    effective_domain (fun x ↦ ((a x : ℝ) : EReal) + g x) = effective_domain g := by
  ext x
  constructor
  · -- Recover `x ∈ dom(g)` by ruling out `g x = ⊤` inside the finite sum.
    intro hx
    rw [mem_effective_domain] at hx ⊢
    by_contra hgx_top
    have hgx_eq_top : g x = ⊤ := by
      exact top_unique (le_of_not_gt hgx_top)
    have hsum_eq_top : ((a x : ℝ) : EReal) + g x = ⊤ := by
      simp [hgx_eq_top, EReal.add_top_of_ne_bot, EReal.coe_ne_bot]
    exact (ne_of_lt hx) hsum_eq_top
  · -- The linear perturbation is finite everywhere, so finiteness of `g x` transfers directly.
    intro hx
    rw [mem_effective_domain] at hx ⊢
    exact EReal.add_lt_top (EReal.coe_ne_top (a x)) hx.ne

/-- The finite linear perturbation of a proper extended-real-valued
function is still proper. -/
theorem isProper_add_toEReal_linear
    (a : StrongDual ℝ E) (hg_proper : IsProperExtendedRealFunction g) :
    IsProperExtendedRealFunction (fun x ↦ ((a x : ℝ) : EReal) + g x) := by
  constructor
  · -- Pointwise `-∞` is impossible because both summands are never `-∞`.
    intro x
    exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot (a x), hg_proper.ne_bot x⟩
  · -- Nonempty effective domain is preserved by the domain-identification helper above.
    rcases hg_proper.effective_domain_nonempty with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    simpa [effective_domain_add_toEReal_linear (a := a) (g := g)] using hx

/-- The finite linear perturbation of a convex function is convex. -/
theorem isConvexFunction_add_toEReal_linear
    (a : StrongDual ℝ E) (hg_convex : is_convex_function g)
    (hg_proper : IsProperExtendedRealFunction g) :
    is_convex_function (fun x ↦ ((a x : ℝ) : EReal) + g x) := by
  -- A continuous linear functional is affine, hence convex on all of `E`.
  have hlinearConvex : ConvexOn ℝ Set.univ (fun x : E ↦ a x) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ α β hα hβ hαβ
    refine le_of_eq ?_
    simp [smul_eq_mul, map_add]
  have hlinearConvexEReal :
      is_convex_function (fun x ↦ ((a x : ℝ) : EReal)) :=
    Function.toEReal_isConvexFunction hlinearConvex
  -- Combine the convex finite linear term with the convex penalty `g`.
  simpa [Pi.add_apply] using
    is_convex_function_pointwise_add hlinearConvexEReal hg_convex
      (fun x ↦ EReal.coe_ne_bot (a x)) hg_proper.ne_bot

/-- The finite linear perturbation of a lower semicontinuous function
remains lower semicontinuous. -/
theorem lowerSemicontinuous_add_toEReal_linear
    (a : StrongDual ℝ E) (hg_closed : LowerSemicontinuous g) :
    LowerSemicontinuous (fun x ↦ ((a x : ℝ) : EReal) + g x) := by
  -- The lifted linear term is continuous, hence lower semicontinuous.
  have hlinear_closed :
      LowerSemicontinuous (fun x ↦ ((a x : ℝ) : EReal)) :=
    Function.toEReal_lowerSemicontinuous_of_continuous a.continuous
  have hsum_closed :
      LowerSemicontinuous ((fun x ↦ ((a x : ℝ) : EReal)) + g) := by
    -- Addition is continuous at every point because the linear term is always finite.
    refine hlinear_closed.add' hg_closed ?_
    intro x
    exact EReal.continuousAt_add (.inl (EReal.coe_ne_top (a x))) (.inl (EReal.coe_ne_bot (a x)))
  simpa [Pi.add_apply] using! hsum_closed

variable [FiniteDimensional ℝ E]

end MirrorC

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {g ω : E → EReal} {σ : ℝ}
variable [FiniteDimensional ℝ E]

/-- Any global minimizer of the Mirror-C auxiliary objective
`x ↦ ⟨a, x⟩ + g(x) + ω(x)` lies in `dom(g) ∩ dom(∂ ω)`. -/
theorem mirror_c_problem_minimizer_mem_domains
    (a : StrongDual ℝ E) (hω : IsBregmanPotentialOn ω (effective_domain g) σ)
    (hqual :
      (intrinsicInterior ℝ (effective_domain g) ∩
        intrinsicInterior ℝ (effective_domain ω)).Nonempty)
    (hg_proper : IsProperExtendedRealFunction g) (hg_convex : is_convex_function g)
    {xStar : E}
    (hxStar : IsMinOn (fun x ↦ ((a x : ℝ) : EReal) + g x + ω x) Set.univ xStar) :
    xStar ∈ effective_domain g ∩ subdifferential_domain ω := by
  let ψ : E → EReal := fun x ↦ ((a x : ℝ) : EReal) + g x
  have hψ_dom : effective_domain ψ = effective_domain g := by
    simpa [ψ] using MirrorC.effective_domain_add_toEReal_linear (a := a) (g := g)
  have hωψ : IsBregmanPotentialOn ω (effective_domain ψ) σ := by
    -- Transport the Bregman-potential hypothesis across the unchanged effective domain.
    simpa [hψ_dom] using hω
  have hψ_proper : IsProperExtendedRealFunction ψ := by
    -- Properness is stable under finite linear perturbations.
    simpa [ψ] using MirrorC.isProper_add_toEReal_linear (g := g) a hg_proper
  have hψ_convex : is_convex_function ψ := by
    -- Convexity is the pointwise sum of the convex linear term and the convex penalty.
    simpa [ψ] using MirrorC.isConvexFunction_add_toEReal_linear (g := g) a hg_convex hg_proper
  simpa [ψ, Pi.add_apply, hψ_dom] using
    composite_minimizer_mem_domains hωψ hψ_proper hψ_convex
      (by simpa [hψ_dom] using hqual) hxStar

/-- If `g` is proper, closed, and convex, and `ω` is a Bregman potential on
`dom(g)`, and `intrinsicInterior ℝ (dom(g)) ∩ intrinsicInterior ℝ (dom(ω))` is nonempty, then the
Mirror-C auxiliary problem
`min_x {⟨a, x⟩ + g(x) + ω(x)}` has a unique minimizer in
`dom(g) ∩ dom(∂ ω)`. -/
theorem existsUnique_mirror_c_problem_minimizer_mem_domains
    (a : StrongDual ℝ E) (hω : IsBregmanPotentialOn ω (effective_domain g) σ)
    (hqual :
      (intrinsicInterior ℝ (effective_domain g) ∩
        intrinsicInterior ℝ (effective_domain ω)).Nonempty)
    (hg_proper : IsProperExtendedRealFunction g) (hg_closed : LowerSemicontinuous g)
    (hg_convex : is_convex_function g) :
    ∃! xStar : E,
      IsMinOn (fun x ↦ ((a x : ℝ) : EReal) + g x + ω x) Set.univ xStar ∧
        xStar ∈ effective_domain g ∩ subdifferential_domain ω := by
  let ψ : E → EReal := fun x ↦ ((a x : ℝ) : EReal) + g x
  have hψ_dom : effective_domain ψ = effective_domain g := by
    simpa [ψ] using MirrorC.effective_domain_add_toEReal_linear (a := a) (g := g)
  have hωψ : IsBregmanPotentialOn ω (effective_domain ψ) σ := by
    -- The Bregman-potential owner hypothesis is unchanged after rewriting the domain.
    simpa [hψ_dom] using hω
  have hψ_proper : IsProperExtendedRealFunction ψ := by
    -- Properness again comes from the finite linear perturbation helper.
    simpa [ψ] using MirrorC.isProper_add_toEReal_linear (g := g) a hg_proper
  have hψ_closed : LowerSemicontinuous ψ := by
    -- Lower semicontinuity is preserved because the perturbation is continuous.
    simpa [ψ] using MirrorC.lowerSemicontinuous_add_toEReal_linear (g := g) a hg_closed
  have hψ_convex : is_convex_function ψ := by
    -- Convexity is preserved by the same finite linear perturbation.
    simpa [ψ] using MirrorC.isConvexFunction_add_toEReal_linear (g := g) a hg_convex hg_proper
  rcases existsUnique_composite_minimizer_mem_domains hωψ hψ_proper hψ_closed hψ_convex
      (by simpa [hψ_dom] using hqual) with
    ⟨xStar, hxStar, huniq⟩
  refine ⟨xStar, ?_, ?_⟩
  · -- Rewrite the canonical owner conclusion back to the source-facing objective.
    simpa [ψ, Pi.add_apply, hψ_dom] using hxStar
  · intro y hy
    -- Uniqueness depends only on the canonical owner problem, so the same witness identifies `y`.
    apply huniq
    simpa [ψ, Pi.add_apply, hψ_dom] using hy


variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {C : Set E} {ω : E → EReal} {σ : ℝ}

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- the lifted linear functional `x ↦ ((a x : ℝ) : EReal)` is convex. -/
private theorem mirrorDescentLinearObjective_isConvexFunction
    (a : StrongDual ℝ E) :
    is_convex_function (fun x ↦ ((a x : ℝ) : EReal)) := by
  -- A continuous linear functional is affine, hence convex on all of `E`.
  have hlinearConvex : ConvexOn ℝ Set.univ (fun x : E ↦ a x) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ α β hα hβ hαβ
    refine le_of_eq ?_
    simp [smul_eq_mul, map_add]
  exact Function.toEReal_isConvexFunction hlinearConvex

omit [FiniteDimensional ℝ E] in
/-- the constrained linear owner objective has effective domain `C`
because the lifted linear term is finite everywhere. -/
private theorem mirrorDescentLinearObjective_effectiveDomain
    (a : StrongDual ℝ E) :
    effective_domain (constrained_problem_objective (fun x ↦ ((a x : ℝ) : EReal)) C) = C := by
  -- Rewrite the constrained objective domain and simplify the finite linear term.
  rw [effective_domain_constrained_problem_objective]
  ext x
  simp [effective_domain]

omit [FiniteDimensional ℝ E] in
/-- the constrained linear owner objective is lower semicontinuous on `E`
when `C` is closed. -/
private theorem constrainedLinearObjective_lowerSemicontinuous
    (a : StrongDual ℝ E) (hC_closed : IsClosed C) :
    LowerSemicontinuous (constrained_problem_objective (fun x ↦ ((a x : ℝ) : EReal)) C) := by
  -- The lifted linear part is continuous, hence lower semicontinuous.
  have hlinear_closed :
      LowerSemicontinuous (fun x ↦ ((a x : ℝ) : EReal)) :=
    Function.toEReal_lowerSemicontinuous_of_continuous a.continuous
  -- The feasible-set indicator is lower semicontinuous exactly when `C` is closed.
  have hindicator_closed : LowerSemicontinuous (δ_ C) :=
    (extendedIndicator_lowerSemicontinuous_iff_isClosed C).2 hC_closed
  have hindicator_ne_bot : ∀ x : E, (δ_ C) x ≠ ⊥ := by
    intro x
    by_cases hx : x ∈ C <;> simp [extendedIndicator, hx]
  have hsum_closed :
      LowerSemicontinuous ((fun x ↦ ((a x : ℝ) : EReal)) + δ_ C) := by
    -- Addition is continuous because the linear term is always finite and the indicator never
    -- takes the value `-∞`.
    refine hlinear_closed.add' hindicator_closed ?_
    intro x
    exact EReal.continuousAt_add (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))
  -- Rewrite the constrained objective into the canonical `f + δ_C` owner form.
  rw [constrained_problem_objective_eq_add_extendedIndicator
    (fun x ↦ ((a x : ℝ) : EReal)) C (fun _ _ ↦ by simp)]
  simpa [Pi.add_apply] using hsum_closed

omit [FiniteDimensional ℝ E] in
/-- at a feasible point, minimizing the constrained linear objective
`constrained_problem_objective (fun z ↦ ((a z : ℝ) : EReal)) C + ω` on `Set.univ`
is equivalent to minimizing `x ↦ ((a x : ℝ) : EReal) + ω x` on `C`. -/
private theorem isMinOn_constrainedLinearObjective_add_potential_univ_iff
    (a : StrongDual ℝ E) (hω : IsBregmanPotentialOn ω C σ) {x : E} (hx : x ∈ C) :
    IsMinOn
        (fun y ↦ constrained_problem_objective (fun z ↦ ((a z : ℝ) : EReal)) C y + ω y)
        Set.univ x ↔
      IsMinOn (fun y ↦ ((a y : ℝ) : EReal) + ω y) C x := by
  constructor
  · intro hmin
    rw [isMinOn_iff]
    intro y hy
    -- On feasible points the owner objective and the source-facing objective agree pointwise.
    simpa [constrained_problem_objective_of_mem (fun z ↦ ((a z : ℝ) : EReal)) hx,
      constrained_problem_objective_of_mem (fun z ↦ ((a z : ℝ) : EReal)) hy] using
      (isMinOn_univ_iff.mp hmin) y
  · intro hmin
    rw [isMinOn_univ_iff]
    intro y
    by_cases hy : y ∈ C
    · -- Feasible comparison points reduce to the constrained minimizer inequality.
      simpa [constrained_problem_objective_of_mem (fun z ↦ ((a z : ℝ) : EReal)) hx,
        constrained_problem_objective_of_mem (fun z ↦ ((a z : ℝ) : EReal)) hy] using
        (isMinOn_iff.mp hmin) y hy
    · -- Outside `C` the constrained owner objective is `⊤`, so the inequality is automatic.
      have hy_top :
          constrained_problem_objective (fun z ↦ ((a z : ℝ) : EReal)) C y + ω y = ⊤ := by
        rw [constrained_problem_objective_of_not_mem (fun z ↦ ((a z : ℝ) : EReal)) hy]
        simpa using EReal.top_add_of_ne_bot (hω.toIsProperExtendedRealFunction.ne_bot y)
      calc
        constrained_problem_objective (fun z ↦ ((a z : ℝ) : EReal)) C x + ω x ≤ ⊤ := le_top
        _ = constrained_problem_objective (fun z ↦ ((a z : ℝ) : EReal)) C y + ω y :=
          hy_top.symm

-- Proof sketch: apply Lemma 9.7 to the Chapter 3 constrained objective
-- `constrained_problem_objective (fun x ↦ ((a x : ℝ) : EReal) + ω x) C`, then rewrite its
-- effective domain with `effective_domain_constrained_problem_objective`. The minimizer
-- hypothesis itself supplies the nonempty-domain witness for the constrained objective, so this
-- reusable companion needs only the convexity and Bregman-potential data.
/-- Under a relative-interior qualification, a feasible minimizer of a finite-linear mirror-descent objective lies in the feasible set and the subdifferential domain of the potential. -/
theorem mirror_descent_problem_minimizer_mem_domains
    (a : StrongDual ℝ E) (hC_convex : Convex ℝ C) (hω : IsBregmanPotentialOn ω C σ)
    (hqual :
      (intrinsicInterior ℝ C ∩ intrinsicInterior ℝ (effective_domain ω)).Nonempty)
    {xStar : E} (hxC : xStar ∈ C)
    (hxStar : IsMinOn (fun x ↦ ((a x : ℝ) : EReal) + ω x) C xStar) :
    xStar ∈ C ∩ subdifferential_domain ω := by
  let ψ : E → EReal := constrained_problem_objective (fun x ↦ ((a x : ℝ) : EReal)) C
  have hψ_eff : effective_domain ψ = C := by
    simpa [ψ] using mirrorDescentLinearObjective_effectiveDomain (C := C) a
  have hωψ : IsBregmanPotentialOn ω (effective_domain ψ) σ := by
    simpa [hψ_eff] using hω
  have hψ_proper : IsProperExtendedRealFunction ψ := by
    refine ⟨?_, ?_⟩
    · intro x
      dsimp [ψ]
      by_cases hx : x ∈ C <;> simp [constrained_problem_objective, hx]
    · -- The feasible minimizer point supplies the nonempty effective-domain witness.
      refine ⟨xStar, ?_⟩
      simpa [hψ_eff] using hxC
  have hψ_convex : is_convex_function ψ := by
    -- Convexity comes from the finite linear functional and the convex feasible set.
    simpa [ψ] using
      is_convex_function_constrained_problem_objective
        (mirrorDescentLinearObjective_isConvexFunction (E := E) a) hC_convex
  have hxStar_univ : IsMinOn (fun x ↦ ψ x + ω x) Set.univ xStar := by
    -- Rewrite the constrained minimizer into the owner global-objective form.
    exact
      (isMinOn_constrainedLinearObjective_add_potential_univ_iff
        (C := C) (ω := ω) (σ := σ) a hω hxC).mpr hxStar
  -- Apply Lemma 9.7 to the constrained linear owner objective.
  simpa [hψ_eff] using
    composite_minimizer_mem_domains hωψ hψ_proper hψ_convex
      (by simpa [hψ_eff] using hqual) hxStar_univ

omit [FiniteDimensional ℝ E] in
/-- the constrained linear owner objective is proper as soon as `C` is
nonempty. -/
private theorem mirrorDescentConstrainedLinearObjective_isProper
    (a : StrongDual ℝ E) (hC_nonempty : C.Nonempty) :
    IsProperExtendedRealFunction
      (constrained_problem_objective (fun x ↦ ((a x : ℝ) : EReal)) C) := by
  constructor
  · -- The constrained linear objective never takes the value `-∞`.
    intro x
    by_cases hx : x ∈ C <;> simp [constrained_problem_objective, hx]
  · -- A feasible point witnesses nonemptiness of the effective domain.
    rcases hC_nonempty with ⟨x0, hx0⟩
    have hψ_eff :
        effective_domain
            (constrained_problem_objective (fun x ↦ ((a x : ℝ) : EReal)) C) = C := by
      simpa using mirrorDescentLinearObjective_effectiveDomain (C := C) a
    refine ⟨x0, ?_⟩
    simpa [hψ_eff] using hx0

omit [FiniteDimensional ℝ E] in
/-- a feasible point of `C` is automatically in the effective domain of
the mirror-descent objective `x ↦ ((a x : ℝ) : EReal) + ω x`. -/
private theorem mirrorDescentObjective_effectiveDomain_nonempty
    (a : StrongDual ℝ E) (hC_nonempty : C.Nonempty) (hω : IsBregmanPotentialOn ω C σ) :
    (C ∩ effective_domain (fun x ↦ ((a x : ℝ) : EReal) + ω x)).Nonempty := by
  rcases hC_nonempty with ⟨x0, hx0⟩
  have hx0ω : x0 ∈ effective_domain ω := hω.subset_effective_domain hx0
  refine ⟨x0, hx0, ?_⟩
  -- The linear term is finite everywhere, so finiteness is inherited from `ω`.
  rw [mem_effective_domain] at hx0ω ⊢
  exact EReal.add_lt_top (EReal.coe_ne_top (a x0)) hx0ω.ne

omit [FiniteDimensional ℝ E] in
/-- global minimizers of the canonical constrained objective are exactly
the feasible minimizers of the source-facing mirror-descent objective. -/
private theorem isMinOn_mirrorDescentConstrainedProblemObjective_iff
    (a : StrongDual ℝ E)
    (hC_dom : (C ∩ effective_domain (fun y ↦ ((a y : ℝ) : EReal) + ω y)).Nonempty)
    {x : E} :
    IsMinOn (constrained_problem_objective (fun y ↦ ((a y : ℝ) : EReal) + ω y) C)
        Set.univ x ↔
      x ∈ C ∧ IsMinOn (fun y ↦ ((a y : ℝ) : EReal) + ω y) C x := by
  -- Rewrite through the Chapter 10 solution-set bridge for `constrained_problem_objective`.
  rw [← mem_unconstrained_problem_solutions_iff]
  rw [unconstrained_problem_solutions_constrained_problem_objective_eq
    (fun y ↦ ((a y : ℝ) : EReal) + ω y) C hC_dom]
  rw [mem_constrained_problem_solutions_iff]

/-- A minimizer of the constrained mirror-descent objective belongs to the feasible set. -/
theorem mirror_descent_problem_minimizer_mem_feasible_set
    (a : StrongDual ℝ E) (hC_convex : Convex ℝ C) (hω : IsBregmanPotentialOn ω C σ)
    (hqual :
      (intrinsicInterior ℝ C ∩ intrinsicInterior ℝ (effective_domain ω)).Nonempty)
    {xStar : E} (hxC : xStar ∈ C)
    (hxStar : IsMinOn (fun x ↦ ((a x : ℝ) : EReal) + ω x) C xStar) :
    xStar ∈ C :=
  (mirror_descent_problem_minimizer_mem_domains a hC_convex hω hqual hxC hxStar).1

/-- A minimizer of the constrained mirror-descent objective belongs to the subdifferential domain of the potential. -/
theorem mirror_descent_problem_minimizer_mem_subdifferential_domain
    (a : StrongDual ℝ E) (hC_convex : Convex ℝ C) (hω : IsBregmanPotentialOn ω C σ)
    (hqual :
      (intrinsicInterior ℝ C ∩ intrinsicInterior ℝ (effective_domain ω)).Nonempty)
    {xStar : E} (hxC : xStar ∈ C)
    (hxStar : IsMinOn (fun x ↦ ((a x : ℝ) : EReal) + ω x) C xStar) :
    xStar ∈ subdifferential_domain ω :=
  (mirror_descent_problem_minimizer_mem_domains a hC_convex hω hqual hxC hxStar).2

-- Proof sketch: apply Lemma 9.7 to
-- the Chapter 3 constrained objective attached to `x ↦ ((a x : ℝ) : EReal) + ω x`; equivalently,
-- this is `((a · : ℝ) : EReal) + δ_C` added to `ω`. The feasible set hypotheses make the
-- constrained objective proper, closed, and convex, and the relative-interior qualification lets
-- Lemma 9.7 upgrade the minimizer into `dom(∂ ω)`. The constrained/global minimizer bridge then
-- rewrites that result back to minimization over `C`.
/-- If `C` is nonempty, closed, and convex and `ω` is a Bregman potential on `C` with a
nonempty intrinsic-interior qualification, the finite-linear constrained objective has a unique
minimizer in `C ∩ dom(∂ ω)`. -/
theorem existsUnique_mirror_descent_problem_minimizer_mem_domains
    (a : StrongDual ℝ E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C)
    (hC_convex : Convex ℝ C) (hω : IsBregmanPotentialOn ω C σ)
    (hqual :
      (intrinsicInterior ℝ C ∩ intrinsicInterior ℝ (effective_domain ω)).Nonempty) :
    ∃! xStar : E,
      IsMinOn (fun x ↦ ((a x : ℝ) : EReal) + ω x) C xStar ∧
        xStar ∈ C ∩ subdifferential_domain ω := by
  let ψ : E → EReal := constrained_problem_objective (fun x ↦ ((a x : ℝ) : EReal)) C
  have hψ_eff : effective_domain ψ = C := by
    simpa [ψ] using mirrorDescentLinearObjective_effectiveDomain (C := C) a
  have hωψ : IsBregmanPotentialOn ω (effective_domain ψ) σ := by
    -- Transport the Bregman-potential hypothesis across the identified effective domain.
    simpa [hψ_eff] using hω
  have hψ_proper : IsProperExtendedRealFunction ψ := by
    -- Properness is the only new owner side condition for Lemma 9.7.
    simpa [ψ] using mirrorDescentConstrainedLinearObjective_isProper (C := C) a hC_nonempty
  have hψ_closed : LowerSemicontinuous ψ := by
    -- Closedness comes from lower semicontinuity of the constrained linear objective.
    simpa [ψ] using constrainedLinearObjective_lowerSemicontinuous (C := C) a hC_closed
  have hψ_convex : is_convex_function ψ := by
    -- Convexity is inherited from the linear functional and the convex feasible set.
    simpa [ψ] using
      is_convex_function_constrained_problem_objective
        (mirrorDescentLinearObjective_isConvexFunction (E := E) a) hC_convex
  rcases existsUnique_composite_minimizer_mem_domains hωψ hψ_proper hψ_closed hψ_convex
      (by simpa [hψ_eff] using hqual) with
    ⟨xStar, hxStar, huniq⟩
  refine ⟨xStar, ?_, ?_⟩
  · have hxStarC : xStar ∈ C := by
      simpa [hψ_eff] using hxStar.2.1
    -- Rewrite the owner minimizer back to the textbook constrained minimizer statement.
    refine ⟨?_, ?_⟩
    · exact
        (isMinOn_constrainedLinearObjective_add_potential_univ_iff
          (C := C) (ω := ω) (σ := σ) a hω hxStarC).mp hxStar.1
    · simpa [hψ_eff] using hxStar.2
  · intro y hy
    have hy_univ :
        IsMinOn (fun x ↦ ψ x + ω x) Set.univ y := by
      -- Push any competing constrained minimizer back to the owner problem.
      exact
        (isMinOn_constrainedLinearObjective_add_potential_univ_iff
          (C := C) (ω := ω) (σ := σ) a hω hy.2.1).mpr hy.1
    apply huniq
    exact ⟨hy_univ, by simpa [hψ_eff] using hy.2⟩

-- Proof sketch: use the Chapter 10 owner-level constrained/global minimizer bridge for
-- `constrained_problem_objective` at the mirror-descent objective
-- `x ↦ ((a x : ℝ) : EReal) + ω x`.
/-- The unique constrained mirror-descent minimizer also globally minimizes the associated
constrained objective on the whole space. -/
theorem existsUnique_mirror_descent_constrained_minimizer
    (a : StrongDual ℝ E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C)
    (hC_convex : Convex ℝ C) (hω : IsBregmanPotentialOn ω C σ)
    (hqual :
      (intrinsicInterior ℝ C ∩ intrinsicInterior ℝ (effective_domain ω)).Nonempty) :
    ∃! xStar : E,
      IsMinOn (constrained_problem_objective (fun x ↦ ((a x : ℝ) : EReal) + ω x) C)
          Set.univ xStar ∧
        xStar ∈ C ∩ subdifferential_domain ω := by
  let f : E → EReal := fun x ↦ ((a x : ℝ) : EReal) + ω x
  have hC_dom : (C ∩ effective_domain f).Nonempty := by
    -- A feasible point of `C` is automatically feasible for the mirror-descent objective.
    simpa [f] using mirrorDescentObjective_effectiveDomain_nonempty
      (C := C) (ω := ω) (σ := σ) a hC_nonempty hω
  rcases existsUnique_mirror_descent_problem_minimizer_mem_domains
      (C := C) (ω := ω) (σ := σ) a hC_nonempty hC_closed hC_convex hω hqual with
    ⟨xStar, hxStar, huniq⟩
  refine ⟨xStar, ?_, ?_⟩
  · -- Transport the source-facing minimizer to the owner constrained objective.
    refine ⟨?_, hxStar.2⟩
    exact
      (isMinOn_mirrorDescentConstrainedProblemObjective_iff
        (C := C) (ω := ω) a hC_dom).mpr ⟨hxStar.2.1, hxStar.1⟩
  · intro y hy
    have hy_source :
        y ∈ C ∧ IsMinOn (fun x ↦ ((a x : ℝ) : EReal) + ω x) C y := by
      -- Pull any owner minimizer back to the source-facing constrained problem.
      exact
        (isMinOn_mirrorDescentConstrainedProblemObjective_iff
          (C := C) (ω := ω) a hC_dom).mp hy.1
    apply huniq
    exact ⟨hy_source.2, hy.2⟩

end
