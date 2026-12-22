/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Optimality.Residual
public import ReasLib.Analysis.Convex.Subdifferential.Optimality
public import ReasLib.Analysis.Convex.Subdifferential.InnerProduct.CoordinatewiseMax
public import ReasLib.Analysis.Convex.Subdifferential.Composition

/-!
# Fritz–John and KKT multipliers for convex inequalities

At a feasible minimizer of a convex inequality-constrained problem,
Fritz–John multipliers give a nonzero nonnegative family of weights
satisfying weighted subdifferential stationarity and complementary
slackness. The existence proof uses the active branches of the
maximum residual formed from the objective gap and the constraint
values.

Slater's condition makes the objective multiplier positive, so the
weights can be normalized to give a KKT certificate. A feasible point
with such a certificate minimizes the convex objective on the feasible
set.

## References

* Amir Beck, *First-Order Methods in Optimization*
  (2017), Chapter 3.
-/

@[expose] public section

namespace ReasLib.Optimization.Optimality



open scoped BigOperators Pointwise

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A scalar `lambda0` together with inequality multipliers `lambda` satisfies the Fritz-John
conditions for the convex problem with objective `f`, constraints `g`, and candidate optimizer
`xstar` when the multipliers are nonnegative, not all zero, satisfy the subdifferential
stationarity condition, and obey complementary slackness. -/
def IsFritzJohnMultiplier
    {m : ℕ} (f : E → ℝ) (g : Fin m → E → ℝ) (xstar : E)
    (lambda0 : ℝ) (lambda : Fin m → ℝ) : Prop :=
    0 ≤ lambda0 ∧
      (∀ i, 0 ≤ lambda i) ∧
      (lambda0 ≠ 0 ∨ ∃ i : Fin m, lambda i ≠ 0) ∧
      (0 : StrongDual ℝ E) ∈
          lambda0 • subdifferentialAt f xstar + ∑ i, lambda i • subdifferentialAt (g i) xstar ∧
        ∀ i, lambda i * g i xstar = 0

/-- Unfolding `IsFritzJohnMultiplier` gives exactly the textbook Fritz-John multiplier
conditions. -/
@[simp] theorem isFritzJohnMultiplier_iff
    {m : ℕ} {f : E → ℝ} {g : Fin m → E → ℝ} {xstar : E}
    {lambda0 : ℝ} {lambda : Fin m → ℝ} :
    IsFritzJohnMultiplier f g xstar lambda0 lambda ↔
      0 ≤ lambda0 ∧
        (∀ i, 0 ≤ lambda i) ∧
        (lambda0 ≠ 0 ∨ ∃ i : Fin m, lambda i ≠ 0) ∧
        (0 : StrongDual ℝ E) ∈
            lambda0 • subdifferentialAt f xstar + ∑ i, lambda i • subdifferentialAt (g i) xstar ∧
          ∀ i, lambda i * g i xstar = 0 :=
  Iff.rfl

/-- Every Fritz-John multiplier has nonnegative scalar coefficient. -/
theorem IsFritzJohnMultiplier.lambda0_nonneg
    {m : ℕ} {f : E → ℝ} {g : Fin m → E → ℝ} {xstar : E}
    {lambda0 : ℝ} {lambda : Fin m → ℝ}
    (h : IsFritzJohnMultiplier f g xstar lambda0 lambda) :
    0 ≤ lambda0 :=
  h.1

/-- Every Fritz-John multiplier vector is componentwise nonnegative. -/
theorem IsFritzJohnMultiplier.nonneg
    {m : ℕ} {f : E → ℝ} {g : Fin m → E → ℝ} {xstar : E}
    {lambda0 : ℝ} {lambda : Fin m → ℝ}
    (h : IsFritzJohnMultiplier f g xstar lambda0 lambda) :
    ∀ i, 0 ≤ lambda i :=
  h.2.1

/-- A Fritz-John multiplier family is not identically zero. -/
theorem IsFritzJohnMultiplier.not_all_zero
    {m : ℕ} {f : E → ℝ} {g : Fin m → E → ℝ} {xstar : E}
    {lambda0 : ℝ} {lambda : Fin m → ℝ}
    (h : IsFritzJohnMultiplier f g xstar lambda0 lambda) :
    lambda0 ≠ 0 ∨ ∃ i : Fin m, lambda i ≠ 0 :=
  h.2.2.1

/-- A Fritz-John multiplier family satisfies the subdifferential stationarity condition. -/
theorem IsFritzJohnMultiplier.stationarity
    {m : ℕ} {f : E → ℝ} {g : Fin m → E → ℝ} {xstar : E}
    {lambda0 : ℝ} {lambda : Fin m → ℝ}
    (h : IsFritzJohnMultiplier f g xstar lambda0 lambda) :
    (0 : StrongDual ℝ E) ∈
        lambda0 • subdifferentialAt f xstar + ∑ i, lambda i • subdifferentialAt (g i) xstar :=
  h.2.2.2.1

/-- A Fritz-John multiplier family satisfies complementary slackness. -/
theorem IsFritzJohnMultiplier.complementary_slackness
    {m : ℕ} {f : E → ℝ} {g : Fin m → E → ℝ} {xstar : E}
    {lambda0 : ℝ} {lambda : Fin m → ℝ}
    (h : IsFritzJohnMultiplier f g xstar lambda0 lambda) :
    ∀ i, lambda i * g i xstar = 0 :=
  h.2.2.2.2

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]


/-- Subtracting a scalar constant does not change the real-valued subdifferential at a point. -/
theorem subdifferentialAtSubConstEq
    (f : E → ℝ) (c : ℝ) (x : E) :
    subdifferentialAt (fun y ↦ f y - c) x = subdifferentialAt f x := by
  -- Rewrite both sides to the real-valued owner predicate and cancel the constant shift.
  ext φ
  change
    ((φ : Module.Dual ℝ E) ∈
        subdifferential (fun y ↦ ((f y - c : ℝ) : EReal)) x) ↔
      ((φ : Module.Dual ℝ E) ∈
        subdifferential (fun y ↦ (f y : EReal)) x)
  rw [mem_subdifferential, mem_subdifferential]
  rw [is_subgradient_at_coe_iff, is_subgradient_at_coe_iff]
  constructor
  · intro h y
    have hy := h y
    linarith
  · intro h y
    have hy := h y
    linarith

/-- An optimal feasible point globally minimizes the residual objective `optimality_residual f (f xstar) g`. -/
theorem isMinOnOptimalityResidualAtOptimalSolution
    {m : ℕ} (f : E → ℝ) (g : Fin m → E → ℝ) (xstar : E)
    (hxstar : xstar ∈ inequality_feasible_set g)
    (hmin : IsMinOn f (inequality_feasible_set g) xstar) :
    IsMinOn (optimality_residual f (f xstar) g) Set.univ xstar := by
  -- First package `f xstar` as the least feasible objective value.
  have hleast : IsLeast (f '' inequality_feasible_set g) (f xstar) := by
    refine ⟨⟨xstar, hxstar, rfl⟩, ?_⟩
    rw [isMinOn_iff] at hmin
    rintro _ ⟨y, hy, rfl⟩
    exact hmin y hy
  -- Then invoke the residual reformulation from Lemma 3.5.
  exact
    (isMinOn_optimality_residual_univ_iff
      (f := f) (fbar := f xstar) (g := g) hleast xstar).mp
      ⟨hxstar, hmin⟩

/-- The coerced residual objective is the pointwise supremum of its explicit residual-coordinate branch family. -/
theorem residualPointwiseSupEqBranchFamily
    {m : ℕ} (f : E → ℝ) (g : Fin m → E → ℝ) (xstar : E) :
    (fun y ↦ ((optimality_residual f (f xstar) g y : ℝ) : EReal)) =
      fun y ↦
        ⨆ i : Fin (m + 1),
          ((optimality_residual_coordinates f (f xstar) g y i : ℝ) : EReal) := by
  -- Compare the finite supremum with its `EReal`-coerced coordinates in both directions.
  funext y
  rw [optimality_residual, coordinatewiseMax_eq_sup']
  rw [Finset.sup'_univ_eq_ciSup]
  apply le_antisymm
  · rcases
      exists_eq_ciSup_of_finite
        (f := optimality_residual_coordinates f (f xstar) g y) with ⟨i, hi⟩
    rw [← hi]
    exact le_iSup (fun i : Fin (m + 1) ↦
      ((optimality_residual_coordinates f (f xstar) g y i : ℝ) : EReal)) i
  · refine iSup_le ?_
    intro i
    exact_mod_cast
      (Finite.le_ciSup_of_le i le_rfl :
        optimality_residual_coordinates f (f xstar) g y i ≤
          ⨆ j : Fin (m + 1), optimality_residual_coordinates f (f xstar) g y j)

/-- At a feasible optimizer, the residual branch supremum at `xstar` is zero. -/
theorem residualBranchSupAtOptimal_eq_zero
    {m : ℕ} (f : E → ℝ) (g : Fin m → E → ℝ) (xstar : E)
    (hxstar : xstar ∈ inequality_feasible_set g) :
    ⨆ j : Fin (m + 1),
        ((optimality_residual_coordinates f (f xstar) g xstar j : ℝ) : EReal) = 0 := by
  -- Evaluate the residual/branch-family normal form at `xstar` and then use feasibility.
  have hresidual :
      optimality_residual f (f xstar) g xstar = 0 :=
    optimality_residual_eq_zero_of_feasible_of_eq_fbar
      (f := f) (fbar := f xstar) (g := g) xstar hxstar rfl
  have hbranch :
      ((optimality_residual f (f xstar) g xstar : ℝ) : EReal) =
        ⨆ j : Fin (m + 1),
          ((optimality_residual_coordinates f (f xstar) g xstar j : ℝ) : EReal) := by
    simpa using
      congrArg (fun h : E → EReal ↦ h xstar)
        (residualPointwiseSupEqBranchFamily (f := f) (g := g) (xstar := xstar))
  simpa [hresidual] using hbranch.symm

/-- Pointwise witnesses for a finite indexed family of sets assemble into the corresponding Minkowski sum. -/
private theorem mem_sum_univ_of_forall_mem
    {α : Type*} [AddCommMonoid α] {n : ℕ}
    {A : Fin n → Set α} {x : Fin n → α}
    (hx : ∀ i, x i ∈ A i) :
    (∑ i, x i) ∈ ∑ i, A i := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      -- Split the last coordinate from the first `n` coordinates and use `Set.mem_add`.
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Set.mem_add]
      refine ⟨∑ i : Fin n, x i.castSucc, ih ?_, x (Fin.last n), hx (Fin.last n), rfl⟩
      intro i
      exact hx i.castSucc

/-- Under convexity and optimality, the zero dual vector belongs to the convex hull of the active residual-branch subdifferentials. -/
theorem zero_mem_convexHull_activeResidualSubdifferential
    {m : ℕ} (f : E → ℝ) (g : Fin m → E → ℝ) (xstar : E)
    (hf : ConvexOn ℝ Set.univ f) (hg : ∀ i : Fin m, ConvexOn ℝ Set.univ (g i))
    (hxstar : xstar ∈ inequality_feasible_set g)
    (hmin : IsMinOn f (inequality_feasible_set g) xstar) :
    (0 : Module.Dual ℝ E) ∈
      convexHull ℝ
        (⋃ i :
          {i : Fin (m + 1) //
            ((optimality_residual_coordinates f (f xstar) g xstar i : ℝ) : EReal) =
              ⨆ j : Fin (m + 1),
                ((optimality_residual_coordinates f (f xstar) g xstar j : ℝ) : EReal)},
          subdifferential
            (fun y ↦
              ((optimality_residual_coordinates f (f xstar) g y i : ℝ) : EReal))
            xstar) := by
  let r : Fin (m + 1) → E → EReal :=
    fun i y ↦ ((optimality_residual_coordinates f (f xstar) g y i : ℝ) : EReal)
  -- Route correction: the previous route stalled because the residual objective was still spelled
  -- as a real-valued `coordinatewiseMax`; first freeze the owner branch family `r`.
  have hresidualMin :
      IsMinOn (optimality_residual f (f xstar) g) Set.univ xstar :=
    isMinOnOptimalityResidualAtOptimalSolution f g xstar hxstar hmin
  have hresidualMinEReal :
      IsMinOn (fun y ↦ ((optimality_residual f (f xstar) g y : ℝ) : EReal)) Set.univ xstar := by
    -- Coercing a real-valued minimizer into `EReal` preserves the same global order relation.
    simpa [isMinOn_univ_iff] using hresidualMin
  have hzero_mem :
      (0 : Module.Dual ℝ E) ∈
        subdifferential (fun y ↦ ((optimality_residual f (f xstar) g y : ℝ) : EReal)) xstar := by
    -- Apply Fermat's criterion to the everywhere-finite residual objective.
    have hdom :
        (effective_domain fun y ↦
          ((optimality_residual f (f xstar) g y : ℝ) : EReal)).Nonempty := by
      refine ⟨xstar, ?_⟩
      simp [effective_domain]
    exact
      (isMinOn_univ_iff_zero_mem_subdifferential
        (f := fun y ↦ ((optimality_residual f (f xstar) g y : ℝ) : EReal)) hdom).mp
        hresidualMinEReal
  have hconvex_constraints :
      ∀ j : Fin m, is_convex_function (r j.castSucc) := by
    -- Each constraint branch is just the coercion of the convex constraint `g j`.
    intro j
    have hbranch : is_convex_function (fun y ↦ ((g j y : ℝ) : EReal)) := by
      refine (is_convex_function_iff_convexOn_toReal ?_).2 ?_
      · intro y hy
        exact EReal.coe_ne_bot _
      · simpa [effective_domain] using hg j
    simpa [r] using hbranch
  have hconvex_last : is_convex_function (r (Fin.last m)) := by
    -- The last branch is the objective gap `f - f xstar`.
    have hgap : ConvexOn ℝ Set.univ (fun y ↦ f y - f xstar) := by
      simpa [sub_eq_add_neg] using! hf.add_const (-f xstar)
    have hbranch : is_convex_function (fun y ↦ ((f y : EReal) - (f xstar : EReal))) := by
      refine (is_convex_function_iff_convexOn_toReal ?_).2 ?_
      · intro y hy
        simpa [EReal.coe_sub] using (EReal.coe_ne_bot (f y - f xstar))
      · have hdomain :
            effective_domain (fun y ↦ ((f y : EReal) - (f xstar : EReal))) = Set.univ := by
          ext y
          simpa [effective_domain, EReal.coe_sub] using
            (EReal.coe_lt_top (f y - f xstar))
        rw [hdomain]
        simpa [EReal.toReal_sub, EReal.coe_ne_top, EReal.coe_ne_bot] using hgap
    simpa [r, EReal.coe_sub] using hbranch
  have hconvex_r : ∀ i : Fin (m + 1), is_convex_function (r i) := by
    -- Split the finite branch index into the constraint coordinates and the final objective one.
    intro i
    rcases Fin.eq_castSucc_or_eq_last i with (⟨j, rfl⟩ | rfl)
    · exact hconvex_constraints j
    · exact hconvex_last
  have h_ne_bot_r : ∀ i : Fin (m + 1), ∀ y : E, r i y ≠ ⊥ := by
    -- Every branch is real-valued, so `⊥` never occurs.
    intro i y
    simp [r]
  have hxInterior : xstar ∈ ⋂ i : Fin (m + 1), interior (effective_domain (r i)) := by
    -- Real-valued branches have full effective domain.
    simp [r, effective_domain]
  have hsubEq :
      subdifferential (fun y ↦ ((optimality_residual f (f xstar) g y : ℝ) : EReal)) xstar =
        convexHull ℝ
          (⋃ i :
            {i : Fin (m + 1) //
              r i xstar = ⨆ j : Fin (m + 1), r j xstar},
            subdifferential (r i) xstar) := by
    -- Rewrite the residual objective to the frozen branch family and invoke the max rule.
    rw [residualPointwiseSupEqBranchFamily (f := f) (g := g) (xstar := xstar)]
    exact
      subdifferential.iSup_eq_convexHull_active
        r xstar h_ne_bot_r hconvex_r hxInterior
  -- Transport the Fermat subgradient membership through the max-rule identification.
  rw [hsubEq] at hzero_mem
  simpa [r] using hzero_mem

-- Proof sketch: set `F := optimality_residual f (f xstar) g`. By Lemma 3.5, the feasible
-- minimality of `xstar` for `f` is equivalent to global minimality of `F`, and `F xstar = 0`.
-- Apply Fermat's rule to obtain `0 ∈ ∂F(xstar)`, then use the finite max-rule for
-- subdifferentials in the owner coordinate presentation of `optimality_residual` to write `0` as
-- a convex combination of active subgradients. Separate the last coordinate, corresponding to
-- `f - f xstar`, from the constraint coordinates and extend inactive multipliers by `0` to obtain
-- the Fritz-John coefficients and complementary slackness.
/-- A feasible minimizer of a convex inequality-constrained problem admits nonnegative, nontrivial
Fritz-John multipliers satisfying subdifferential stationarity and complementary slackness. -/
theorem exists_fritz_john_multipliers_of_isMinOn
    {m : ℕ} (f : E → ℝ) (g : Fin m → E → ℝ) (xstar : E)
    (hf : ConvexOn ℝ Set.univ f) (hg : ∀ i : Fin m, ConvexOn ℝ Set.univ (g i))
    (hxstar : xstar ∈ inequality_feasible_set g)
    (hmin : IsMinOn f (inequality_feasible_set g) xstar) :
    ∃ (lambda0 : ℝ) (lambda : Fin m → ℝ),
      IsFritzJohnMultiplier f g xstar lambda0 lambda := by
  let r : Fin (m + 1) → E → EReal :=
    fun i y ↦ ((optimality_residual_coordinates f (f xstar) g y i : ℝ) : EReal)
  let active : Fin (m + 1) → Prop :=
    fun i => r i xstar = ⨆ j : Fin (m + 1), r j xstar
  -- Reduce the theorem to the active-branch convex-hull representation of the residual problem.
  have hactiveHull :
      (0 : Module.Dual ℝ E) ∈
        convexHull ℝ
          (⋃ i :
            {i : Fin (m + 1) // active i},
            subdifferential
              (fun y ↦
                r i y)
              xstar) :=
    by
      simpa [r, active] using
        zero_mem_convexHull_activeResidualSubdifferential
          f g xstar hf hg hxstar hmin
  have hsup_zero :
      ⨆ j : Fin (m + 1), r j xstar = 0 := by
    -- Normalize the active-value threshold to the residual value `0` at the optimizer.
    simpa [r] using residualBranchSupAtOptimal_eq_zero (f := f) (g := g) (xstar := xstar) hxstar
  -- Route correction: first flatten the active convex-hull witness into explicit sample data.
  rw [mem_convexHull_iff_exists_fintype] at hactiveHull
  rcases hactiveHull with ⟨ι, _, w, z, hw_nonneg, hw_sum, hz_mem, hsum_zero⟩
  have hz_branch :
      ∀ a, ∃ i : Fin (m + 1), active i ∧ z a ∈ subdifferential (r i) xstar := by
    intro a
    simpa using hz_mem a
  choose k hk_active hz_sub using hz_branch
  classical
  let s : Fin (m + 1) → Finset ι := fun i ↦ Finset.univ.filter (fun a ↦ k a = i)
  let lam : Fin (m + 1) → ℝ := fun i ↦ Finset.sum (s i) fun a ↦ w a
  let uBranch : Fin (m + 1) → Module.Dual ℝ E := fun i ↦ Finset.sum (s i) fun a ↦ w a • z a
  have hlam_nonneg : ∀ i, 0 ≤ lam i := by
    -- Each branch coefficient is a sum of nonnegative convex-hull weights.
    intro i
    unfold lam s
    exact Finset.sum_nonneg fun a ha ↦ hw_nonneg a
  have hlam_sum : ∑ i : Fin (m + 1), lam i = 1 := by
    -- Reindex the sample weights by their branch label.
    have hfiber :
        ∑ i : Fin (m + 1), lam i = ∑ a : ι, w a := by
      unfold lam s
      simpa using
      (Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset ι))
        (t := (Finset.univ : Finset (Fin (m + 1))))
        (g := k)
        (h := fun a ha ↦ by simp)
        (f := w))
    exact hfiber.trans hw_sum
  have huBranch_sum_zero : ∑ i : Fin (m + 1), uBranch i = 0 := by
    -- Reindex the sample subgradient sum by the same branch partition.
    have hfiber :
        ∑ i : Fin (m + 1), uBranch i = ∑ a : ι, w a • z a := by
      unfold uBranch s
      simpa using
      (Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset ι))
        (t := (Finset.univ : Finset (Fin (m + 1))))
        (g := k)
        (h := fun a ha ↦ by simp)
        (f := fun a ↦ w a • z a))
    exact hfiber.trans hsum_zero
  have hlam_inactive : ∀ i, ¬ active i → lam i = 0 := by
    -- An inactive branch receives no samples from the active union witness.
    intro i hi
    unfold lam s
    refine Finset.sum_eq_zero ?_
    intro a ha
    exfalso
    exact hi <| by
      have hki : k a = i := (Finset.mem_filter.mp ha).2
      simpa [hki] using hk_active a
  have hbranch_nonempty : ∀ i : Fin (m + 1), (subdifferential (r i) xstar).Nonempty := by
    intro i
    rcases Fin.eq_castSucc_or_eq_last i with (⟨j, rfl⟩ | rfl)
    · -- Constraint branches are the real-valued constraints viewed in `EReal`.
      rcases subdifferentialAt_nonempty_of_convexOn (f := g j) (hf := hg j) xstar with ⟨ξ, hξ⟩
      rw [subdifferentialAt, strongDualSubdifferential_eq_image_subdifferential] at hξ
      have himage :
          ξ ∈
            (LinearMap.toContinuousLinearMap : (Module.Dual ℝ E) ≃ₗ[ℝ] StrongDual ℝ E) ''
              subdifferential (fun y ↦ ((g j y : ℝ) : EReal)) xstar := hξ
      rcases himage with ⟨φ, hφ, _⟩
      exact ⟨φ, by simpa [r] using hφ⟩
    · -- The last branch is the shifted objective `f - f xstar`.
      have hgap : ConvexOn ℝ Set.univ (fun y ↦ f y - f xstar) := by
        simpa [sub_eq_add_neg] using! hf.add_const (-f xstar)
      rcases
          subdifferentialAt_nonempty_of_convexOn
            (f := fun y ↦ f y - f xstar) (hf := hgap) xstar with
        ⟨ξ, hξ⟩
      rw [subdifferentialAt, strongDualSubdifferential_eq_image_subdifferential] at hξ
      have himage :
          ξ ∈
            (LinearMap.toContinuousLinearMap : (Module.Dual ℝ E) ≃ₗ[ℝ] StrongDual ℝ E) ''
              subdifferential
                (fun y ↦ (((f y - f xstar : ℝ) : ℝ) : EReal))
                xstar := hξ
      rcases himage with ⟨φ, hφ, _⟩
      exact ⟨φ, by simpa [r] using hφ⟩
  have huBranch_mem : ∀ i, uBranch i ∈ lam i • subdifferential (r i) xstar := by
    intro i
    by_cases hlam_zero : lam i = 0
    · -- If the branch total is zero, every weight on that fiber vanishes, so the branch sum is `0`.
      have hweight_zero :
          ∀ a ∈ s i, w a = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a ha ↦ hw_nonneg a).1 <| by
          simpa [lam] using hlam_zero
      have hu_zero : uBranch i = 0 := by
        unfold uBranch
        refine Finset.sum_eq_zero ?_
        intro a ha
        rw [hweight_zero a ha, zero_smul]
      rcases hbranch_nonempty i with ⟨φ, hφ⟩
      rw [Set.mem_smul_set]
      refine ⟨φ, hφ, ?_⟩
      rw [hlam_zero, hu_zero]
      simp
    · have hlam_pos : 0 < lam i := by
        exact lt_of_le_of_ne (hlam_nonneg i) (by simpa [eq_comm] using hlam_zero)
      let ν : ι → ℝ := fun a ↦ w a / lam i
      have hν_nonneg : ∀ a ∈ s i, 0 ≤ ν a := by
        intro a ha
        exact div_nonneg (hw_nonneg a) (le_of_lt hlam_pos)
      have hν_sum : Finset.sum (s i) ν = 1 := by
        -- Normalize the positive fiber weights to a convex combination on branch `i`.
        calc
          Finset.sum (s i) ν = Finset.sum (s i) w / lam i := by
            unfold ν
            rw [Finset.sum_div]
          _ = lam i / lam i := by rw [show Finset.sum (s i) w = lam i by rfl]
          _ = 1 := div_self hlam_zero
      have havg_mem :
          Finset.sum (s i) (fun a ↦ ν a • z a) ∈ subdifferential (r i) xstar := by
        -- Average the sampled subgradients inside the convex branch subdifferential.
        refine (convex_subdifferential (r i) xstar).sum_mem (t := s i) hν_nonneg hν_sum ?_
        intro a ha
        have hki : k a = i := by
          simpa [s] using ha
        simpa [hki] using hz_sub a
      have hu_eq :
          uBranch i = lam i • Finset.sum (s i) (fun a ↦ ν a • z a) := by
        -- Pull the common branch total back out after normalizing the weights.
        unfold uBranch ν
        calc
          Finset.sum (s i) (fun a ↦ w a • z a) =
              Finset.sum (s i) (fun a ↦ lam i • ((w a / lam i) • z a)) := by
                refine Finset.sum_congr rfl ?_
                intro a ha
                have hscalar : lam i * (w a / lam i) = w a := by
                  field_simp [hlam_zero]
                rw [smul_smul, hscalar]
          _ = lam i • Finset.sum (s i) (fun a ↦ (w a / lam i) • z a) := by
            rw [Finset.smul_sum]
      rw [Set.mem_smul_set]
      exact ⟨Finset.sum (s i) (fun a ↦ ν a • z a), havg_mem, hu_eq.symm⟩
  have hu_scaled :
      ∀ i, ∃ φ : Module.Dual ℝ E, φ ∈ subdifferential (r i) xstar ∧ lam i • φ = uBranch i := by
    intro i
    simpa [Set.mem_smul_set] using huBranch_mem i
  choose φ hφ_mem hφ_eq using hu_scaled
  let φs : Fin (m + 1) → StrongDual ℝ E := fun i ↦ LinearMap.toContinuousLinearMap (φ i)
  have hφs_mem : ∀ i, φs i ∈ strongDualSubdifferential (r i) xstar := by
    intro i
    have himage :
        φs i ∈
          (LinearMap.toContinuousLinearMap : (Module.Dual ℝ E) ≃ₗ[ℝ] StrongDual ℝ E) ''
            subdifferential (r i) xstar := by
      exact ⟨φ i, hφ_mem i, rfl⟩
    simpa [φs, strongDualSubdifferential_eq_image_subdifferential] using himage
  have hscaled_mem :
      ∀ i, lam i • φs i ∈ lam i • strongDualSubdifferential (r i) xstar := by
    intro i
    exact Set.smul_mem_smul_set (hφs_mem i)
  have hsum_owner : ∑ i : Fin (m + 1), lam i • φ i = 0 := by
    -- Replace each aggregated branch contribution by its chosen subgradient witness.
    calc
      ∑ i : Fin (m + 1), lam i • φ i = ∑ i : Fin (m + 1), uBranch i := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        exact hφ_eq i
      _ = 0 := huBranch_sum_zero
  have hsum_strong : ∑ i : Fin (m + 1), lam i • φs i = 0 := by
    -- Transport the owner equality to the continuous-dual side in one step.
    have hmap :=
      congrArg
        (LinearMap.toContinuousLinearMap : (Module.Dual ℝ E) → StrongDual ℝ E)
        hsum_owner
    simpa [φs, map_sum, map_smul] using hmap
  have hstationarity_total :
      (0 : StrongDual ℝ E) ∈
        ∑ i : Fin (m + 1), lam i • strongDualSubdifferential (r i) xstar := by
    -- Assemble the branchwise witnesses into the full finite Minkowski sum.
    have hmem :=
      mem_sum_univ_of_forall_mem
        (A := fun i : Fin (m + 1) ↦ lam i • strongDualSubdifferential (r i) xstar)
        (x := fun i : Fin (m + 1) ↦ lam i • φs i)
        hscaled_mem
    simpa [hsum_strong] using hmem
  have hstationarity :
      (0 : StrongDual ℝ E) ∈
        lam (Fin.last m) • subdifferentialAt f xstar +
          ∑ i : Fin m, lam i.castSucc • subdifferentialAt (g i) xstar := by
    -- Split the objective branch from the constraint branches, then remove the constant shift.
    have hshifted :
        (0 : StrongDual ℝ E) ∈
          ∑ i : Fin m, lam i.castSucc • subdifferentialAt (g i) xstar +
            lam (Fin.last m) • subdifferentialAt (fun y ↦ f y - f xstar) xstar := by
      simpa [r, Fin.sum_univ_castSucc, subdifferentialAt] using hstationarity_total
    have hobjective :
        (0 : StrongDual ℝ E) ∈
          ∑ i : Fin m, lam i.castSucc • subdifferentialAt (g i) xstar +
            lam (Fin.last m) • subdifferentialAt f xstar := by
      simpa [subdifferentialAtSubConstEq] using hshifted
    simpa [add_comm] using hobjective
  have hnot_all_zero :
      lam (Fin.last m) ≠ 0 ∨ ∃ i : Fin m, lam i.castSucc ≠ 0 := by
    -- Otherwise every branch coefficient would vanish, contradicting `∑ i, λ i = 1`.
    by_contra hzero
    push Not at hzero
    have hall_zero : ∀ i : Fin (m + 1), lam i = 0 := by
      intro i
      rcases Fin.eq_castSucc_or_eq_last i with (⟨j, rfl⟩ | rfl)
      · exact hzero.2 j
      · exact hzero.1
    have hsum_zero' : (∑ i : Fin (m + 1), lam i) = 0 := by
      simp [hall_zero]
    linarith [hlam_sum]
  have hcomplementary :
      ∀ i : Fin m, lam i.castSucc * g i xstar = 0 := by
    intro i
    by_cases hi : active i.castSucc
    · -- Active constraint branches have value `0` because the residual supremum is zero.
      have hgi_ereal : ((g i xstar : ℝ) : EReal) = 0 := by
        calc
          ((g i xstar : ℝ) : EReal) = r i.castSucc xstar := by simp [r]
          _ = ⨆ j : Fin (m + 1), r j xstar := hi
          _ = 0 := hsup_zero
      have hgi : g i xstar = 0 := by
        exact_mod_cast hgi_ereal
      simp [hgi]
    · -- Inactive branches already carry zero coefficient.
      simp [hlam_inactive _ hi]
  refine ⟨lam (Fin.last m), fun i ↦ lam i.castSucc, ?_⟩
  refine ⟨hlam_nonneg (Fin.last m), ?_⟩
  refine ⟨fun i ↦ hlam_nonneg i.castSucc, ?_⟩
  refine ⟨hnot_all_zero, ?_⟩
  exact ⟨hstationarity, hcomplementary⟩

end


section KKTContext

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {m : ℕ} {f : E → ℝ} {g : Fin m → E → ℝ} {xstar : E}

/-- A multiplier vector `lambda` satisfies the KKT conditions for the inequality-constrained
problem with objective `f`, constraints `g`, and candidate optimizer `xstar` when it is a
normalized Fritz-John multiplier, equivalently when it is componentwise nonnegative, satisfies the
subdifferential stationarity condition, and obeys complementary slackness. -/
def IsKKTMultiplier
    {m : ℕ} (f : E → ℝ) (g : Fin m → E → ℝ) (xstar : E) (lambda : Fin m → ℝ) : Prop :=
  ReasLib.Optimization.Optimality.IsFritzJohnMultiplier f g xstar 1 lambda

-- Proof sketch: in one direction, specialize the Fritz-John fields at `lambda0 = 1`, rewrite
-- `1 • subdifferentialAt f xstar` as `subdifferentialAt f xstar`, and discard the automatic
-- clauses `0 ≤ 1` and `1 ≠ 0`. In the other direction, assemble the KKT nonnegativity,
-- stationarity, and complementary-slackness data into the Fritz-John predicate at `lambda0 = 1`.
/-- Unfolding `IsKKTMultiplier` gives exactly the textbook KKT multiplier conditions:
componentwise nonnegativity, subdifferential stationarity, and complementary slackness. -/
@[simp] theorem isKKTMultiplier_iff {lambda : Fin m → ℝ} :
    IsKKTMultiplier f g xstar lambda ↔
      (∀ i : Fin m, 0 ≤ lambda i) ∧
        (0 : StrongDual ℝ E) ∈
            subdifferentialAt f xstar + ∑ i : Fin m, lambda i • subdifferentialAt (g i) xstar ∧
          ∀ i : Fin m, lambda i * g i xstar = 0 := by
  change ReasLib.Optimization.Optimality.IsFritzJohnMultiplier f g xstar 1 lambda ↔
      (∀ i : Fin m, 0 ≤ lambda i) ∧
        (0 : StrongDual ℝ E) ∈
            subdifferentialAt f xstar + ∑ i : Fin m, lambda i • subdifferentialAt (g i) xstar ∧
          ∀ i : Fin m, lambda i * g i xstar = 0
  rw [ReasLib.Optimization.Optimality.isFritzJohnMultiplier_iff]
  simp

/-- Every KKT multiplier vector is componentwise nonnegative. -/
theorem IsKKTMultiplier.nonneg
    {lambda : Fin m → ℝ} (h : IsKKTMultiplier f g xstar lambda) :
    ∀ i : Fin m, 0 ≤ lambda i :=
  (isKKTMultiplier_iff.mp h).1

/-- Every KKT multiplier vector satisfies the subdifferential stationarity condition. -/
theorem IsKKTMultiplier.stationarity
    {lambda : Fin m → ℝ} (h : IsKKTMultiplier f g xstar lambda) :
    (0 : StrongDual ℝ E) ∈
        subdifferentialAt f xstar + ∑ i : Fin m, lambda i • subdifferentialAt (g i) xstar :=
  (isKKTMultiplier_iff.mp h).2.1

/-- Every KKT multiplier vector satisfies complementary slackness. -/
theorem IsKKTMultiplier.complementary_slackness
    {lambda : Fin m → ℝ} (h : IsKKTMultiplier f g xstar lambda) :
    ∀ i : Fin m, lambda i * g i xstar = 0 :=
  (isKKTMultiplier_iff.mp h).2.2

end KKTContext

section ConvexProblemContext

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {m : ℕ} (f : E → ℝ) (g : Fin m → E → ℝ) (xstar : E)

omit [FiniteDimensional ℝ E] in
/-- Membership in a weighted finite sum of subdifferentials yields explicit indexed subgradient witnesses. -/
private theorem existsWeightedSubgradientFamily_of_mem_sum
    {m : ℕ} {g : Fin m → E → ℝ} {xstar : E}
    {lambda : Fin m → ℝ} {z : StrongDual ℝ E}
    (hz : z ∈ ∑ i : Fin m, lambda i • subdifferentialAt (g i) xstar) :
    ∃ phi : Fin m → StrongDual ℝ E,
      (∀ i : Fin m, phi i ∈ subdifferentialAt (g i) xstar) ∧
        ∑ i : Fin m, lambda i • phi i = z := by
  induction m generalizing z with
  | zero =>
      -- The empty Minkowski sum contains only `0`, so the witness family is empty.
      simp at hz
      refine ⟨fun i ↦ Fin.elim0 i, ?_, ?_⟩
      · intro i
        exact Fin.elim0 i
      · simpa using hz.symm
  | succ m ih =>
      -- Peel off the last constraint term, unpack the prefix recursively, then rebuild the family.
      rw [Fin.sum_univ_castSucc, Set.mem_add] at hz
      rcases hz with ⟨zPrefix, hzPrefix, zLast, hzLast, hzEq⟩
      rcases ih hzPrefix with ⟨phiPrefix, hphiPrefix_mem, hphiPrefix_sum⟩
      rw [Set.mem_smul_set] at hzLast
      rcases hzLast with ⟨phiLast, hphiLast_mem, hzLastEq⟩
      refine ⟨fun i ↦ Fin.lastCases phiLast (fun j ↦ phiPrefix j) i, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa using hphiLast_mem
        · simpa using hphiPrefix_mem j
      · calc
          ∑ i : Fin (m + 1),
              lambda i • Fin.lastCases phiLast (fun j ↦ phiPrefix j) i
              =
                ∑ i : Fin m, lambda i.castSucc • phiPrefix i +
                  lambda (Fin.last m) • phiLast := by
                  simp [Fin.sum_univ_castSucc, Fin.lastCases]
          _ = zPrefix + zLast := by rw [hphiPrefix_sum, hzLastEq]
          _ = z := hzEq

/-- Membership in `subdifferentialAt h x` yields the supporting inequality at every comparison point. -/
private theorem subgradientInequality_of_mem_subdifferentialAt
    {h : E → ℝ} {x y : E} {phi : StrongDual ℝ E}
    (hphi : phi ∈ subdifferentialAt h x) :
    h y ≥ h x + phi (y - x) := by
  -- Rewrite the strong-dual membership back to the owner subdifferential predicate.
  rw [subdifferentialAt, strongDualSubdifferential_eq_image_subdifferential] at hphi
  rcases hphi with ⟨phi', hphi', rfl⟩
  rw [mem_subdifferential, is_subgradient_at_coe_iff] at hphi'
  simpa using hphi' y

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A nonzero nonnegative multiplier vector has strictly negative weighted sum at a strict feasible point. -/
private theorem weightedConstraintSum_lt_zero_of_strict_feasible
    {lambda : Fin m → ℝ} {x : E}
    (hx : ∀ i : Fin m, g i x < 0)
    (hlambda : ∀ i : Fin m, 0 ≤ lambda i)
    (hlambda_nonzero : ∃ i : Fin m, lambda i ≠ 0) :
    ∑ i : Fin m, lambda i * g i x < 0 := by
  rcases hlambda_nonzero with ⟨j, hj⟩
  have hj_pos : 0 < lambda j := lt_of_le_of_ne (hlambda j) (Ne.symm hj)
  have hterm_nonpos : ∀ i : Fin m, lambda i * g i x ≤ 0 := by
    intro i
    exact mul_nonpos_of_nonneg_of_nonpos (hlambda i) (le_of_lt (hx i))
  have hj_term_neg : lambda j * g j x < 0 := mul_neg_of_pos_of_neg hj_pos (hx j)
  -- Sum the coordinatewise bounds and use the strictly negative `j`-term.
  have hsum_lt : ∑ i : Fin m, lambda i * g i x < ∑ i : Fin m, (0 : ℝ) := by
    refine Finset.sum_lt_sum (fun i _ ↦ hterm_nonpos i) ?_
    exact ⟨j, by simp, hj_term_neg⟩
  simpa using hsum_lt

/-- Under Slater's condition, a Fritz-John multiplier has nonzero objective coefficient. -/
private theorem fritzJohnLambda0_ne_zero_of_slaters_condition
    {lambda0 : ℝ} {lambda : Fin m → ℝ}
    (hslater : slaters_condition g)
    (hfj : ReasLib.Optimization.Optimality.IsFritzJohnMultiplier f g xstar lambda0 lambda) :
    lambda0 ≠ 0 := by
  intro hzero
  rcases (slaters_condition_iff g).mp hslater with ⟨xbar, hxbar⟩
  have hlambda_nonzero : ∃ i : Fin m, lambda i ≠ 0 := by
    rcases hfj.not_all_zero with h0 | hlambda_nonzero
    · exact False.elim (h0 hzero)
    · exact hlambda_nonzero
  have hstrict_sum :
      ∑ i : Fin m, lambda i * g i xbar < 0 :=
    weightedConstraintSum_lt_zero_of_strict_feasible
      (g := g) hxbar hfj.nonneg hlambda_nonzero
  have hconstraint_sum_mem :
      (0 : StrongDual ℝ E) ∈ ∑ i : Fin m, lambda i • subdifferentialAt (g i) xstar := by
    have hstationarity := hfj.stationarity
    rw [Set.mem_add] at hstationarity
    rcases hstationarity with ⟨phi0Scaled, hphi0Scaled_mem, z, hz, hsum_zero⟩
    rw [Set.mem_smul_set] at hphi0Scaled_mem
    rcases hphi0Scaled_mem with ⟨phi0, hphi0_mem, hphi0Scaled_eq⟩
    have hphi0Scaled_zero : phi0Scaled = 0 := by
      simpa [hzero] using hphi0Scaled_eq.symm
    have hz_zero : z = 0 := by
      rw [hphi0Scaled_zero, zero_add] at hsum_zero
      exact hsum_zero
    simpa [hz_zero] using hz
  rcases
      existsWeightedSubgradientFamily_of_mem_sum
        (g := g) (xstar := xstar) (lambda := lambda) hconstraint_sum_mem with
    ⟨phi, hphi_mem, hphi_sum⟩
  have hweighted_support :
      ∑ i : Fin m, lambda i * (g i xstar + phi i (xbar - xstar)) ≤
        ∑ i : Fin m, lambda i * g i xbar := by
    -- Apply each subgradient inequality at the strict Slater point and sum the results.
    refine Finset.sum_le_sum ?_
    intro i hi
    exact
      mul_le_mul_of_nonneg_left
        (subgradientInequality_of_mem_subdifferentialAt
          (x := xstar) (y := xbar) (h := g i) (phi := phi i) (hphi_mem i))
        (hfj.nonneg i)
  have hconstraint_zero : ∑ i : Fin m, lambda i * g i xstar = 0 := by
    refine Finset.sum_eq_zero ?_
    intro i hi
    simpa using hfj.complementary_slackness i
  have hdual_zero :
      ∑ i : Fin m, lambda i * phi i (xbar - xstar) = 0 := by
    have hEval := congrArg (fun psi : StrongDual ℝ E ↦ psi (xbar - xstar)) hphi_sum
    simpa [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] using hEval
  have hbar_nonneg : 0 ≤ ∑ i : Fin m, lambda i * g i xbar := by
    have hrewritten :
        ∑ i : Fin m, lambda i * g i xstar +
            ∑ i : Fin m, lambda i * phi i (xbar - xstar) ≤
          ∑ i : Fin m, lambda i * g i xbar := by
      simpa [mul_add, Finset.sum_add_distrib] using hweighted_support
    rw [hconstraint_zero, hdual_zero, zero_add] at hrewritten
    exact hrewritten
  linarith

/-- Under convexity, feasibility, minimality, and Slater's condition, a KKT multiplier exists. -/
theorem exists_kkt_multiplier_of_isMinOn_of_slaters_condition
    (hf : ConvexOn ℝ Set.univ f)
    (hg : ∀ i : Fin m, ConvexOn ℝ Set.univ (g i))
    (hxstar : xstar ∈ inequality_feasible_set g)
    (hmin : IsMinOn f (inequality_feasible_set g) xstar)
    (hslater : slaters_condition g) :
    ∃ lambda : Fin m → ℝ, IsKKTMultiplier f g xstar lambda := by
  rcases
      ReasLib.Optimization.Optimality.exists_fritz_john_multipliers_of_isMinOn f g xstar hf hg hxstar hmin with
    ⟨lambda0, lambda, hfj⟩
  have hlambda0_ne :
      lambda0 ≠ 0 :=
    fritzJohnLambda0_ne_zero_of_slaters_condition
      (f := f) (g := g) (xstar := xstar) hslater hfj
  let mu : Fin m → ℝ := fun i ↦ lambda0⁻¹ * lambda i
  refine ⟨mu, ?_⟩
  rw [isKKTMultiplier_iff]
  refine ⟨?_, ?_, ?_⟩
  · -- Normalize the nonnegative Fritz-John multipliers by the positive scalar `lambda0`.
    intro i
    exact mul_nonneg (inv_nonneg.mpr hfj.lambda0_nonneg) (hfj.nonneg i)
  · -- Unpack the Fritz-John stationarity witnesses, divide the equality by `lambda0`, and
    -- reassemble the normalized KKT stationarity membership.
    have hstationarity := hfj.stationarity
    rw [Set.mem_add] at hstationarity
    rcases hstationarity with ⟨phi0Scaled, hphi0Scaled_mem, z, hz, hsum_zero⟩
    rw [Set.mem_smul_set] at hphi0Scaled_mem
    rcases hphi0Scaled_mem with ⟨phi0, hphi0_mem, hphi0Scaled_eq⟩
    rcases
        existsWeightedSubgradientFamily_of_mem_sum
          (g := g) (xstar := xstar) (lambda := lambda) hz with
      ⟨phi, hphi_mem, hphi_sum⟩
    have hfj_sum_zero :
        lambda0 • phi0 + ∑ i : Fin m, lambda i • phi i = 0 := by
      calc
        lambda0 • phi0 + ∑ i : Fin m, lambda i • phi i = phi0Scaled + z := by
          rw [hphi0Scaled_eq, hphi_sum]
        _ = 0 := hsum_zero
    have hnormalized_sum :
        phi0 + ∑ i : Fin m, mu i • phi i = 0 := by
      have hscaled :=
        congrArg (fun ψ : StrongDual ℝ E ↦ lambda0⁻¹ • ψ) hfj_sum_zero
      simpa [mu, Finset.smul_sum, smul_add, smul_smul, mul_assoc, hlambda0_ne] using hscaled
    have hphi_scaled_mem :
        ∀ i : Fin m, mu i • phi i ∈ mu i • subdifferentialAt (g i) xstar := by
      intro i
      exact Set.smul_mem_smul_set (hphi_mem i)
    have hsum_mem :
        (∑ i : Fin m, mu i • phi i) ∈
          ∑ i : Fin m, mu i • subdifferentialAt (g i) xstar :=
      mem_sum_univ_of_forall_mem (A := fun i ↦ mu i • subdifferentialAt (g i) xstar)
        (x := fun i ↦ mu i • phi i) hphi_scaled_mem
    rw [Set.mem_add]
    refine ⟨phi0, hphi0_mem, ∑ i : Fin m, mu i • phi i, hsum_mem, ?_⟩
    simp [hnormalized_sum]
  · -- Complementary slackness survives the same normalization.
    intro i
    have hscaled :=
      congrArg (fun t : ℝ ↦ lambda0⁻¹ * t) (hfj.complementary_slackness i)
    simpa [mu, mul_assoc] using hscaled

/-- A feasible point satisfying the KKT conditions is optimal for the convex inequality-constrained problem. -/
theorem isMinOn_of_mem_inequality_feasible_set_of_isKKTMultiplier
    (lambda : Fin m → ℝ)
    (hf : ConvexOn ℝ Set.univ f)
    (hg : ∀ i : Fin m, ConvexOn ℝ Set.univ (g i))
    (hxstar : xstar ∈ inequality_feasible_set g)
    (hlambda : IsKKTMultiplier f g xstar lambda) :
    IsMinOn f (inequality_feasible_set g) xstar := by
  rw [isMinOn_iff]
  intro x hx
  have hx_feasible : ∀ i : Fin m, g i x ≤ 0 := by
    simpa [mem_inequality_feasible_set] using hx
  have hstationarity_mem := hlambda.stationarity
  rw [Set.mem_add] at hstationarity_mem
  rcases hstationarity_mem with ⟨phi0, hphi0_mem, z, hz, hstationarity⟩
  rcases
      existsWeightedSubgradientFamily_of_mem_sum
        (g := g) (xstar := xstar) (lambda := lambda) hz with
    ⟨phi, hphi_mem, hphi_sum⟩
  have hobjective_support :
      f x ≥ f xstar + phi0 (x - xstar) :=
    subgradientInequality_of_mem_subdifferentialAt
      (x := xstar) (y := x) (h := f) (phi := phi0) hphi0_mem
  have hweighted_support :
      ∑ i : Fin m, lambda i * (g i xstar + phi i (x - xstar)) ≤
        ∑ i : Fin m, lambda i * g i x := by
    -- Sum the constraint-side subgradient inequalities after multiplying by `lambda i ≥ 0`.
    refine Finset.sum_le_sum ?_
    intro i hi
    exact
      mul_le_mul_of_nonneg_left
        (subgradientInequality_of_mem_subdifferentialAt
          (x := xstar) (y := x) (h := g i) (phi := phi i) (hphi_mem i))
        (hlambda.nonneg i)
  have hconstraint_zero : ∑ i : Fin m, lambda i * g i xstar = 0 := by
    -- Complementary slackness forces every weighted constraint term at `xstar` to vanish.
    refine Finset.sum_eq_zero ?_
    intro i hi
    simpa using hlambda.complementary_slackness i
  have hconstraint_nonpos : ∑ i : Fin m, lambda i * g i x ≤ 0 := by
    refine Finset.sum_nonpos ?_
    intro i hi
    exact mul_nonpos_of_nonneg_of_nonpos (hlambda.nonneg i) (hx_feasible i)
  have hdual_nonpos : ∑ i : Fin m, lambda i * phi i (x - xstar) ≤ 0 := by
    have hrewritten :
        ∑ i : Fin m, lambda i * g i xstar +
            ∑ i : Fin m, lambda i * phi i (x - xstar) ≤
          ∑ i : Fin m, lambda i * g i x := by
      simpa [mul_add, Finset.sum_add_distrib] using hweighted_support
    rw [hconstraint_zero] at hrewritten
    linarith
  have hstationarity_zero :
      phi0 (x - xstar) + ∑ i : Fin m, lambda i * phi i (x - xstar) = 0 := by
    have hsum_zero :
        phi0 + ∑ i : Fin m, lambda i • phi i = 0 := by
      calc
        phi0 + ∑ i : Fin m, lambda i • phi i = phi0 + z := by rw [hphi_sum]
        _ = 0 := hstationarity
    have hEval := congrArg (fun psi : StrongDual ℝ E ↦ psi (x - xstar)) hsum_zero
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] using hEval
  have hphi0_nonneg : 0 ≤ phi0 (x - xstar) := by
    linarith
  -- Combine the objective supporting inequality with the nonnegativity forced by stationarity.
  linarith

end ConvexProblemContext


end ReasLib.Optimization.Optimality
