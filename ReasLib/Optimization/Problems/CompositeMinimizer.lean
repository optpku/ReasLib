/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Optimization.Bregman
public import ReasLib.Analysis.Convex.StrongConvexity
public import ReasLib.Analysis.Convex.ProperFunction
public import ReasLib.Analysis.Convex.SubdifferentialSum
public import ReasLib.Analysis.Convex.SubdifferentialExistence
public import ReasLib.Analysis.Convex.Subdifferential.Optimality
public import ReasLib.Topology.Semicontinuity.EReal

/-!
# Minimizers of Bregman-regularized objectives

In a finite-dimensional real normed space, a proper, lower semicontinuous convex
function `ψ` plus a Bregman potential `ω` on its effective domain has a unique
global minimizer. If the intrinsic interiors of the two effective domains intersect,
the subdifferential sum rule splits the zero subgradient at that minimizer and
shows that `ω` has a subgradient there.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 9.
-/

universe u

open scoped Pointwise

@[expose] public section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {ψ ω : E → EReal} {σ : ℝ}

/-- The constrained-potential spelling
`x ↦ (ω + δ_(effective_domain ψ))(x) + ψ(x)` agrees pointwise with the raw composite objective
`x ↦ ψ(x) + ω(x)`. -/
theorem constrainedPotentialAdd_psi_eq_compositeObjective
    (hω : IsBregmanPotentialOn ω (effective_domain ψ) σ) :
    (fun x ↦ ω x + (δ_ (effective_domain ψ)) x + ψ x) = (fun x ↦ ψ x + ω x) := by
  funext x
  by_cases hx : x ∈ effective_domain ψ
  · -- On feasible points the indicator vanishes, so only commutativity of addition remains.
    simp [extendedIndicator_of_mem hx, add_comm]
  · have hψ_top : ψ x = ⊤ := le_antisymm le_top (not_lt.mp hx)
    have hinner_top : (ω + δ_ (effective_domain ψ)) x = ⊤ := by
      simpa [Pi.add_apply, extendedIndicator_of_not_mem hx] using
        EReal.add_top_of_ne_bot (hω.ne_bot x)
    have hright_top : ψ x + ω x = ⊤ := by
      rw [hψ_top]
      simpa using EReal.top_add_of_ne_bot (hω.ne_bot x)
    calc
      ω x + (δ_ (effective_domain ψ)) x + ψ x = ⊤ := by
        simpa [Pi.add_apply, extendedIndicator_of_not_mem hx, hψ_top, add_assoc] using
          EReal.add_top_of_ne_bot (hω.ne_bot x)
      _ = ψ x + ω x := hright_top.symm

/-- The raw composite objective inherits `σ`-strong convexity from the
constrained potential `ω + δ_(effective_domain ψ)` and the convex perturbation `ψ`. -/
theorem compositeObjectiveStronglyConvex
    (hω : IsBregmanPotentialOn ω (effective_domain ψ) σ)
    (hψ_proper : IsProperExtendedRealFunction ψ) (hψ_convex : is_convex_function ψ) :
    is_strongly_convex_function (fun x ↦ ψ x + ω x) σ := by
  have hindicator_ne_bot : ∀ x, (δ_ (effective_domain ψ)) x ≠ ⊥ := by
    intro x
    by_cases hx : x ∈ effective_domain ψ
    · simp [extendedIndicator_of_mem hx]
    · simp [extendedIndicator_of_not_mem hx]
  have hconstrained :
      is_strongly_convex_function (fun x ↦ (ω + δ_ (effective_domain ψ)) x) σ := by
    -- Package the stored `StrongConvexOn` owner for `ω + δ_(effective_domain ψ)` back into the
    -- Chapter 5 strong-convexity predicate.
    refine (is_strongly_convex_function_iff_strongConvexOn_toReal).mpr ?_
    refine ⟨hω.sigma_pos, ?_, hω.strongConvexOn_add_indicator⟩
    intro x
    rw [Pi.add_apply, EReal.add_ne_bot_iff]
    exact ⟨hω.ne_bot x, hindicator_ne_bot x⟩
  have hsum :
      is_strongly_convex_function
        (fun x ↦ (ω + δ_ (effective_domain ψ)) x + ψ x) σ :=
    is_strongly_convex_function_add_of_is_convex_function
      hconstrained hψ_convex hψ_proper.ne_bot
  -- Rewrite the constrained-potential spelling back to the composite objective.
  simpa [Pi.add_apply, constrainedPotentialAdd_psi_eq_compositeObjective hω] using hsum

/-- The composite objective is proper because `ψ` supplies one feasible
point and `ω` is finite on `effective_domain ψ`. -/
theorem compositeObjectiveProper
    (hω : IsBregmanPotentialOn ω (effective_domain ψ) σ)
    (hψ_proper : IsProperExtendedRealFunction ψ) :
    IsProperExtendedRealFunction (fun x ↦ ψ x + ω x) := by
  refine ⟨?_, ?_⟩
  · intro x
    rw [EReal.add_ne_bot_iff]
    exact ⟨hψ_proper.ne_bot x, hω.ne_bot x⟩
  · rcases hψ_proper.effective_domain_nonempty with ⟨x, hxψ⟩
    have hxω : x ∈ effective_domain ω := hω.subset_effective_domain hxψ
    refine ⟨x, ?_⟩
    exact mem_effective_domain.mpr <|
      EReal.add_lt_top (ne_of_lt (mem_effective_domain.mp hxψ))
        (ne_of_lt (mem_effective_domain.mp hxω))

/-- Lower semicontinuity of `ψ + ω` comes from lower semicontinuity of the
summands and the fact that neither summand ever takes the value `-∞`. -/
theorem compositeObjectiveClosed
    (hω : IsBregmanPotentialOn ω (effective_domain ψ) σ)
    (hψ_proper : IsProperExtendedRealFunction ψ) (hψ_closed : LowerSemicontinuous ψ) :
    LowerSemicontinuous (fun x ↦ ψ x + ω x) := by
  -- Addition is continuous at every point once the `-∞` branch is ruled out for both summands.
  refine hψ_closed.add' hω.closed ?_
  intro x
  exact EReal.continuousAt_add (.inr (hω.ne_bot x)) (.inl (hψ_proper.ne_bot x))

/-- In finite-dimensional normed spaces, closed strongly convex extended-
real-valued functions with nonempty effective domain have unique global minimizers. -/
private theorem existsUnique_isMinOn_univ_of_closed_strongly_convex_normed
    {f : E → EReal} {σ : ℝ} (hf : is_strongly_convex_function f σ)
    (hdom : (effective_domain f).Nonempty) (hclosed : LowerSemicontinuous f) :
    ∃! xStar : E, IsMinOn f Set.univ xStar := by
  have hproper : IsProperExtendedRealFunction f := ⟨hf.ne_bot, hdom⟩
  have hconv : is_convex_function f := by
    refine (is_convex_function_iff_convexOn_toReal (f := f) (fun x _ ↦ hf.ne_bot x)).2 ?_
    exact
      ((strongConvexOn_toReal_of_is_strongly_convex_function hf).strictConvexOn hf.sigma_pos).convexOn
  -- First choose one effective-domain point with a subgradient to control the sublevel geometry.
  obtain ⟨x0, hx0, hg_nonempty⟩ :=
    exists_subdifferentiable_point_in_effective_domain_of_convex
      f hconv hdom
  obtain ⟨g, hg⟩ := hg_nonempty
  have hlevel :
      ∀ a : ℝ, Bornology.IsBounded {x | f x ≤ (a : EReal)} :=
    boundedRealSublevelSets_of_stronglyConvexSubgradient hf x0 hx0 hg
  -- Bounded real sublevel sets plus lower semicontinuity yield one global minimizer.
  obtain ⟨xStar, hxStar, hxStarMin⟩ :=
    exists_isMinOn_univ_of_bounded_real_sublevelSets f hproper hclosed hlevel
  refine ⟨xStar, hxStarMin, ?_⟩
  intro y hy
  have hstrict :
      StrictConvexOn ℝ (effective_domain f) (fun z ↦ (f z).toReal) :=
    (strongConvexOn_toReal_of_is_strongly_convex_function hf).strictConvexOn hf.sigma_pos
  have hy_zero : (0 : Module.Dual ℝ E) ∈ ∂ f(y) :=
    (isMinOn_univ_iff_zero_mem_subdifferential (f := f) hdom).mp hy
  have hy_dom : y ∈ effective_domain f := (mem_subdifferential.mp hy_zero).1
  have hxStarMinReal :
      IsMinOn (fun z ↦ (f z).toReal) (effective_domain f) xStar := by
    rw [isMinOn_iff]
    intro z hz
    have hxStar_coe : (((f xStar).toReal : ℝ) : EReal) = f xStar := by
      exact EReal.coe_toReal (ne_of_lt (mem_effective_domain.mp hxStar)) (hf.ne_bot xStar)
    have hz_coe : (((f z).toReal : ℝ) : EReal) = f z := by
      exact EReal.coe_toReal (ne_of_lt (mem_effective_domain.mp hz)) (hf.ne_bot z)
    have hmin : f xStar ≤ f z := (isMinOn_iff.mp hxStarMin) z (by simp)
    rw [← hxStar_coe, ← hz_coe] at hmin
    exact_mod_cast hmin
  have hyMinReal :
      IsMinOn (fun z ↦ (f z).toReal) (effective_domain f) y := by
    rw [isMinOn_iff]
    intro z hz
    have hy_coe : (((f y).toReal : ℝ) : EReal) = f y := by
      exact EReal.coe_toReal (ne_of_lt (mem_effective_domain.mp hy_dom)) (hf.ne_bot y)
    have hz_coe : (((f z).toReal : ℝ) : EReal) = f z := by
      exact EReal.coe_toReal (ne_of_lt (mem_effective_domain.mp hz)) (hf.ne_bot z)
    have hmin : f y ≤ f z := (isMinOn_iff.mp hy) z (by simp)
    rw [← hy_coe, ← hz_coe] at hmin
    exact_mod_cast hmin
  -- Strict convexity identifies any two global minimizers once both lie in the effective domain.
  exact (StrictConvexOn.eq_of_isMinOn (x := xStar) (y := y) hstrict
    hxStarMinReal hyMinReal hxStar hy_dom).symm

/-- Every global minimizer of `x ↦ ψ x + ω x` belongs to `dom(ψ)`. -/
theorem compositeMinimizer_mem_effectiveDomain
    (hω : IsBregmanPotentialOn ω (effective_domain ψ) σ)
    (hψ_proper : IsProperExtendedRealFunction ψ)
    {xStar : E} (hxStar : IsMinOn (fun x ↦ ψ x + ω x) Set.univ xStar) :
    xStar ∈ effective_domain ψ := by
  -- Compare the minimizer with one known feasible point coming from properness of `ψ`.
  rcases hψ_proper.effective_domain_nonempty with ⟨x0, hx0ψ⟩
  have hx0ω : x0 ∈ effective_domain ω := hω.subset_effective_domain hx0ψ
  have hmin : ψ xStar + ω xStar ≤ ψ x0 + ω x0 := by
    simpa using (isMinOn_iff.mp hxStar) x0 (by simp)
  have hsum_finite_rhs : ψ x0 + ω x0 < ⊤ := by
    exact EReal.add_lt_top (ne_of_lt (mem_effective_domain.mp hx0ψ))
      (ne_of_lt (mem_effective_domain.mp hx0ω))
  have hsum_finite : ψ xStar + ω xStar < ⊤ := lt_of_le_of_lt hmin hsum_finite_rhs
  by_contra hxStar_dom
  have hψ_top : ψ xStar = ⊤ := le_antisymm le_top (not_lt.mp hxStar_dom)
  have hsum_top : ψ xStar + ω xStar = ⊤ := by
    rw [hψ_top]
    simpa using EReal.top_add_of_ne_bot (hω.ne_bot xStar)
  exact (ne_of_lt hsum_finite) hsum_top

omit [FiniteDimensional ℝ E] in
/-- Any explicit splitting of the zero subgradient of `ψ + ω` at `xStar`
into a `ψ`-subgradient and an `ω`-subgradient already certifies `xStar ∈ dom(∂ω)`. -/
private theorem mem_subdifferentialDomain_of_zeroSubgradientSplit
    {xStar : E}
    (hsplit :
      ∃ gψ gω : Module.Dual ℝ E,
        gψ ∈ ∂ψ(xStar) ∧
        gω ∈ ∂ω(xStar) ∧
        gψ + gω = (0 : Module.Dual ℝ E)) :
    xStar ∈ subdifferential_domain ω := by
  rcases hsplit with ⟨_, gω, _, hgω, _⟩
  -- The `ω`-component of the split zero subgradient is already the required witness.
  exact mem_subdifferential_domain.mpr ⟨gω, hgω⟩

/-- Under the intrinsic-interior qualification, the subdifferential of the
binary composite objective `x ↦ ψ x + ω x` splits exactly as `∂ψ(xStar) + ∂ω(xStar)`. -/
private theorem subdifferentialCompositeObjective_eq_sumSubdifferential
    (hω : IsBregmanPotentialOn ω (effective_domain ψ) σ)
    (hψ_proper : IsProperExtendedRealFunction ψ) (hψ_convex : is_convex_function ψ)
    (hqual :
      (intrinsicInterior ℝ (effective_domain ψ) ∩
        intrinsicInterior ℝ (effective_domain ω)).Nonempty)
    (xStar : E) :
    subdifferential (fun x ↦ ψ x + ω x) xStar =
      ∂ψ(xStar) + ∂ω(xStar) := by
  let F : Fin 2 → E → EReal := fun i =>
    match i with
    | 0 => ψ
    | 1 => ω
  have hneBot : ∀ i : Fin 2, ∀ y : E, F i y ≠ ⊥ := by
    intro i y
    fin_cases i
    · simpa [F] using hψ_proper.ne_bot y
    · simpa [F] using hω.ne_bot y
  have hconvF : ∀ i : Fin 2, is_convex_function (F i) := by
    intro i
    fin_cases i
    · simpa [F] using hψ_convex
    · simpa [F] using hω.convex
  have hqualF : (⋂ i : Fin 2, intrinsicInterior ℝ (effective_domain (F i))).Nonempty := by
    rcases hqual with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    -- Repackage the binary intrinsic-interior hypothesis in the finite-family shape used by
    -- the Chapter 3 exact sum rule.
    simp only [Set.mem_iInter]
    intro i
    fin_cases i
    · simpa [F] using hx.1
    · simpa [F] using hx.2
  have hsumBase :
      subdifferential (fun y ↦ ∑ i : Fin 2, F i y) xStar =
        ∑ i : Fin 2, ∂(F i)(xStar) :=
    Subdifferential.sum_eq_of_intrinsicInterior
      (f := F) (x := xStar) hneBot hconvF hqualF
  have hsumLeft : (fun y ↦ ∑ i : Fin 2, F i y) = (fun y ↦ ψ y + ω y) := by
    funext y
    simp [F, Fin.sum_univ_two]
  have hsumRight : (∑ i : Fin 2, ∂(F i)(xStar)) = ∂ψ(xStar) + ∂ω(xStar) := by
    simp [F, Fin.sum_univ_two]
  -- Route correction: rewrite the lifted two-point family back to the textbook binary objective
  -- on both the primal sum and the summed subdifferential.
  calc
    subdifferential (fun x ↦ ψ x + ω x) xStar =
        subdifferential (fun y ↦ ∑ i : Fin 2, F i y) xStar := by
          rw [hsumLeft]
    _ = ∑ i : Fin 2, ∂(F i)(xStar) := hsumBase
    _ = ∂ψ(xStar) + ∂ω(xStar) := hsumRight

/-- A global minimizer of `x ↦ ψ x + ω x` yields explicit subgradients
`gψ ∈ ∂ψ(xStar)` and `gω ∈ ∂ω(xStar)` satisfying `gψ + gω = 0`. -/
private theorem existsZeroSplitSubgradientOfCompositeMinimizer
    (hω : IsBregmanPotentialOn ω (effective_domain ψ) σ)
    (hψ_proper : IsProperExtendedRealFunction ψ) (hψ_convex : is_convex_function ψ)
    (hqual :
      (intrinsicInterior ℝ (effective_domain ψ) ∩
        intrinsicInterior ℝ (effective_domain ω)).Nonempty)
    {xStar : E} (hxStar : IsMinOn (fun x ↦ ψ x + ω x) Set.univ xStar) :
    ∃ gψ gω : Module.Dual ℝ E,
      gψ ∈ ∂ ψ(xStar) ∧
      gω ∈ ∂ ω(xStar) ∧
      gψ + gω = (0 : Module.Dual ℝ E) := by
  let hproper := compositeObjectiveProper hω hψ_proper
  have hzero :
      (0 : Module.Dual ℝ E) ∈ subdifferential (fun x ↦ ψ x + ω x) xStar := by
    -- Fermat gives stationarity for the unconstrained composite objective once properness
    -- supplies a nonempty effective domain.
    exact
      (isMinOn_univ_iff_zero_mem_subdifferential
        (f := fun x ↦ ψ x + ω x) hproper.effective_domain_nonempty).mp hxStar
  rw [subdifferentialCompositeObjective_eq_sumSubdifferential
    hω hψ_proper hψ_convex hqual] at hzero
  rw [Set.mem_add] at hzero
  rcases hzero with ⟨gψ, hgψ, gω, hgω, hsum⟩
  -- Unpack the pointwise set-sum witness into the explicit split used downstream.
  exact ⟨gψ, gω, hgψ, hgω, hsum⟩

/-- A global minimizer of `x ↦ ψ x + ω x` lies in `dom(ψ) ∩ dom(∂ ω)` under the
intrinsic-interior qualification for the exact subdifferential sum rule. -/
theorem composite_minimizer_mem_domains
    (hω : IsBregmanPotentialOn ω (effective_domain ψ) σ)
    (hψ_proper : IsProperExtendedRealFunction ψ) (hψ_convex : is_convex_function ψ)
    (hqual :
      (intrinsicInterior ℝ (effective_domain ψ) ∩
        intrinsicInterior ℝ (effective_domain ω)).Nonempty)
    {xStar : E} (hxStar : IsMinOn (fun x ↦ ψ x + ω x) Set.univ xStar) :
    xStar ∈ effective_domain ψ ∩ subdifferential_domain ω := by
  refine ⟨?_, ?_⟩
  · -- The minimizer is feasible because the composite objective is finite at every minimizer.
    exact compositeMinimizer_mem_effectiveDomain hω hψ_proper hxStar
  · -- Fermat plus the exact sum rule provides an `ω`-subgradient witness at the minimizer.
    exact mem_subdifferentialDomain_of_zeroSubgradientSplit <|
      existsZeroSplitSubgradientOfCompositeMinimizer hω hψ_proper hψ_convex hqual hxStar

/-- The composite problem has a unique global minimizer, and that minimizer
lies in `dom(ψ)`. -/
theorem existsUnique_composite_minimizer_mem_effectiveDomain
    (hω : IsBregmanPotentialOn ω (effective_domain ψ) σ)
    (hψ_proper : IsProperExtendedRealFunction ψ) (hψ_closed : LowerSemicontinuous ψ)
    (hψ_convex : is_convex_function ψ) :
    ∃! xStar : E,
      IsMinOn (fun x ↦ ψ x + ω x) Set.univ xStar ∧ xStar ∈ effective_domain ψ := by
  let hstrong :=
    compositeObjectiveStronglyConvex hω hψ_proper hψ_convex
  let hproper :=
    compositeObjectiveProper hω hψ_proper
  let hclosed :=
    compositeObjectiveClosed hω hψ_proper hψ_closed
  rcases existsUnique_isMinOn_univ_of_closed_strongly_convex_normed
      hstrong hproper.effective_domain_nonempty hclosed with
    ⟨xStar, hxStar, huniq⟩
  refine ⟨xStar, ?_, ?_⟩
  · -- Pair the unique minimizer with the already-verified `dom(ψ)` membership.
    exact ⟨hxStar, compositeMinimizer_mem_effectiveDomain hω hψ_proper hxStar⟩
  · intro y hy
    exact huniq y hy.1

-- Proof sketch: use `hω.strongConvexOn_add_indicator` to view `x ↦ ψ x + ω x` as a proper closed
-- `σ`-strongly convex extended-real-valued function on `effective_domain ψ`, then apply the
-- normed-space strong-convex minimizer theorem proved above to obtain a unique global minimizer.
-- The companion theorem `composite_minimizer_mem_domains` supplies the domain-membership
-- conclusion for that minimizer.
/-- If `ω` is a Bregman potential on `dom(ψ)` and `ψ` is proper, closed, and convex, and the
intrinsic interiors of `dom(ψ)` and `dom(ω)` intersect, the composite problem has a unique
minimizer in `dom(ψ) ∩ dom(∂ ω)`. -/
theorem existsUnique_composite_minimizer_mem_domains
    (hω : IsBregmanPotentialOn ω (effective_domain ψ) σ)
    (hψ_proper : IsProperExtendedRealFunction ψ) (hψ_closed : LowerSemicontinuous ψ)
    (hψ_convex : is_convex_function ψ)
    (hqual :
      (intrinsicInterior ℝ (effective_domain ψ) ∩
        intrinsicInterior ℝ (effective_domain ω)).Nonempty) :
    ∃! xStar : E,
      IsMinOn (fun x ↦ ψ x + ω x) Set.univ xStar ∧
        xStar ∈ effective_domain ψ ∩ subdifferential_domain ω := by
  rcases existsUnique_composite_minimizer_mem_effectiveDomain hω hψ_proper hψ_closed hψ_convex with
    ⟨xStar, hxStar, huniq⟩
  refine ⟨xStar, ?_, ?_⟩
  · -- Reuse the previously constructed unique minimizer and upgrade its domain certificate from
    -- `dom(ψ)` to `dom(ψ) ∩ dom(∂ω)` via the companion theorem above.
    refine ⟨hxStar.1, ?_⟩
    exact composite_minimizer_mem_domains hω hψ_proper hψ_convex hqual hxStar.1
  · intro y hy
    -- Uniqueness still depends only on the global minimizer component; the extra
    -- `subdifferential_domain` witness is proof-irrelevant for identifying the optimizer.
    exact huniq y ⟨hy.1, hy.2.1⟩

end
