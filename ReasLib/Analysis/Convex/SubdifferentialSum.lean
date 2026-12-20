/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.SubgradientDirectionalDerivative
public import ReasLib.Analysis.Convex.Sublinear
public import ReasLib.Analysis.Convex.DirectionalDerivative
public import ReasLib.Analysis.Convex.Subdifferential
public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
public import ReasLib.Analysis.Convex.PartialInfimum
public import ReasLib.Analysis.Convex.StrongDualSubdifferential
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Subdifferentials of finite sums

The Minkowski sum of the subdifferentials is contained in the
subdifferential of the pointwise sum. For convex extended-real functions,
the module gives equality at common interior points of the finite
domains. In finite dimensions, functions avoiding `⊥` also satisfy the
sum rule at every point when their effective domains have a common
relative interior point.

The finite-dimensional rules include a continuous-dual form and a
specialization to finite sums of real-valued convex functions.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 3.
-/

@[expose] public section

universe u v

open scoped BigOperators Pointwise Topology

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]
variable {ι : Type u}

/-- The finite Minkowski sum of subdifferentials is contained in the subdifferential of the
corresponding finite pointwise sum. -/
theorem sum_subdifferential_subset_subdifferential_finset_sumOn
    (f : ι → E → EReal) (x : E) (s : Finset ι) :
    s.sum (fun i ↦ ∂ (f i)(x)) ⊆ ∂ (fun y ↦ s.sum (fun i ↦ f i y))(x) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · intro g hg
    simpa [subdifferential_zero (E := E) (x := x)] using hg
  · intro i s hi ih g hg
    rw [Finset.sum_insert hi, Set.mem_add] at hg
    rcases hg with ⟨g₁, hg₁, g₂, hg₂, rfl⟩
    have hg₂' : g₂ ∈ ∂ (fun y ↦ s.sum (fun j ↦ f j y))(x) := ih hg₂
    have hsum :
        g₁ + g₂ ∈ ∂ (f i + fun y ↦ s.sum (fun j ↦ f j y))(x) := by
      have hmem : g₁ + g₂ ∈ ∂ (f i)(x) + ∂ (fun y ↦ s.sum (fun j ↦ f j y))(x) := by
        rw [Set.mem_add]
        exact ⟨g₁, hg₁, g₂, hg₂', rfl⟩
      exact
        sum_subdifferential_subset_subdifferential_add
          (f i) (fun y ↦ s.sum (fun j ↦ f j y)) x hmem
    -- Rewrite the insert-step sum into a binary pointwise sum before applying the two-term rule.
    simpa [Finset.sum_insert, hi, Pi.add_apply] using! hsum

end

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]
variable {ι : Type u} [Fintype ι]

/-- The sum of the subdifferentials of a finite family of extended-real-valued functions is
contained in the subdifferential of their pointwise sum. -/
theorem sum_subdifferential_subset_subdifferential_finset_sum
    (f : ι → E → EReal) (x : E) :
    (∑ i, ∂ f i(x)) ⊆ ∂ (fun y ↦ ∑ i, f i y)(x) := by
  classical
  -- Specialize the finite-sum helper to the universal finite set of indices.
  simpa using
    sum_subdifferential_subset_subdifferential_finset_sumOn
      (f := f) (x := x) (s := Finset.univ)

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type u}

/-- Every subgradient of a sum of two convex functions at a common interior finite-domain
point decomposes into a sum of subgradients of the two functions. -/
lemma mem_sum_subdifferential_of_mem_subdifferential_add_at_commonInterior
    {f₁ f₂ : E → EReal} {x : E}
    (hconvex₁ : is_convex_function f₁)
    (hconvex₂ : is_convex_function f₂)
    (hx₁ : x ∈ interior (finite_domain f₁))
    (hx₂ : x ∈ interior (finite_domain f₂))
    {g : Module.Dual ℝ E}
    (hg : g ∈ ∂(f₁ + f₂)(x)) :
    g ∈ ∂ f₁(x) + ∂ f₂(x) := by
  have hproper₁ : IsProperExtendedRealFunction f₁ :=
    properExtendedRealFunctionOfConvexInteriorFiniteDomain
      (f := f₁) (x := x) hconvex₁ hx₁
  have hproper₂ : IsProperExtendedRealFunction f₂ :=
    properExtendedRealFunctionOfConvexInteriorFiniteDomain
      (f := f₂) (x := x) hconvex₂ hx₂
  have hsumConvex : is_convex_function (f₁ + f₂) := by
    exact is_convex_function_pointwise_add hconvex₁ hconvex₂
      hproper₁.ne_bot
      hproper₂.ne_bot
  have hxSum : x ∈ interior (finite_domain (f₁ + f₂)) :=
    memInterior_finiteDomain_add_of_memInteriors hconvex₁ hconvex₂ hx₁ hx₂
  let p₁ : E → ℝ := fun d ↦ (directional_derivative f₁ x d).toReal
  let p₂ : E → ℝ := fun d ↦ (directional_derivative f₂ x d).toReal
  obtain ⟨hp₁_hom, hp₁_add⟩ :=
    directionalDerivativeToRealSublinear_of_memInterior_finiteDomain
      (f := f₁) (x := x) hconvex₁ hx₁
  obtain ⟨hp₂_hom, hp₂_add⟩ :=
    directionalDerivativeToRealSublinear_of_memInterior_finiteDomain
      (f := f₂) (x := x) hconvex₂ hx₂
  have hg_dom : ∀ d : E, g d ≤ p₁ d + p₂ d := by
    intro d
    have hpair :
        (g d : EReal) ≤ directional_derivative (f₁ + f₂) x d :=
      subgradientPairing_leDirectionalDerivative_of_memInterior_finiteDomain
        (f := f₁ + f₂) (x := x) (d := d) hsumConvex hxSum hg
    have hsum_coe :
        directional_derivative (f₁ + f₂) x d =
          (((directional_derivative (f₁ + f₂) x d).toReal : ℝ) : EReal) :=
      directionalDerivative_eq_coe_toReal_of_memInterior_finiteDomain
        (f := f₁ + f₂) (x := x) (v := d) hsumConvex hxSum
    have hdd_le :
        (directional_derivative (f₁ + f₂) x d).toReal ≤ p₁ d + p₂ d :=
      directionalDerivativeToReal_add_le_of_memInteriors hconvex₁ hconvex₂ hx₁ hx₂
    have hbound :
        (g d : EReal) ≤ (((p₁ d + p₂ d : ℝ) : ℝ) : EReal) := by
      rw [hsum_coe] at hpair
      exact hpair.trans (EReal.coe_le_coe hdd_le)
    exact EReal.coe_le_coe_iff.mp hbound
  obtain ⟨g₁, g₂, hg_eq, hg₁_le, hg₂_le⟩ :=
    exists_linearSplit_le_sublinearSum hp₁_hom hp₁_add hp₂_hom hp₂_add hg_dom
  have hg₁_sub : g₁ ∈ ∂ f₁(x) :=
    dominatedLinearFunctional_memSubdifferential_of_memInterior_finiteDomain
      (f := f₁) (x := x) hconvex₁ hx₁ hg₁_le
  have hg₂_sub : g₂ ∈ ∂ f₂(x) :=
    dominatedLinearFunctional_memSubdifferential_of_memInterior_finiteDomain
      (f := f₂) (x := x) hconvex₂ hx₂ hg₂_le
  rw [Set.mem_add]
  exact ⟨g₁, hg₁_sub, g₂, hg₂_sub, hg_eq.symm⟩

/-- At a common interior point of the finite domains of two convex functions on a real
normed space, the subdifferential of their sum is the sum of their subdifferentials. -/
theorem subdifferential_add_eq_sum_subdifferential_at_commonInterior
    (f₁ f₂ : E → EReal) (x : E)
    (hconvex₁ : is_convex_function f₁)
    (hconvex₂ : is_convex_function f₂)
    (hx₁ : x ∈ interior (finite_domain f₁))
    (hx₂ : x ∈ interior (finite_domain f₂)) :
    ∂ (f₁ + f₂)(x) = ∂ f₁(x) + ∂ f₂(x) := by
  apply Set.Subset.antisymm
  · intro g hg
    exact mem_sum_subdifferential_of_mem_subdifferential_add_at_commonInterior
      hconvex₁ hconvex₂ hx₁ hx₂ hg
  · exact sum_subdifferential_subset_subdifferential_add f₁ f₂ x

/-- At a common interior finite-domain point of convex functions, the subdifferential of
every finite partial sum equals the finite Minkowski sum of their subdifferentials. -/
theorem subdifferential_finset_sum_eq_sum_subdifferential_sumOn
    (f : ι → E → EReal) (x : E) (s : Finset ι)
    (hconvex : ∀ i ∈ s, is_convex_function (f i))
    (hx : ∀ i ∈ s, x ∈ interior (finite_domain (f i))) :
    ∂ (fun y ↦ s.sum (fun i ↦ f i y))(x) = s.sum (fun i ↦ ∂ (f i)(x)) := by
  classical
  revert hconvex hx
  refine Finset.induction_on s ?_ ?_
  · intro hconvex hx
    ext g
    simp [subdifferential_zero (E := E) (x := x)]
  · intro i s hi ih hconvex hx
    have hconvex_i : is_convex_function (f i) := hconvex i (Finset.mem_insert_self i s)
    have hx_i : x ∈ interior (finite_domain (f i)) := hx i (Finset.mem_insert_self i s)
    have hconvex_s : ∀ j ∈ s, is_convex_function (f j) := by
      intro j hj
      exact hconvex j (Finset.mem_insert_of_mem hj)
    have hx_s : ∀ j ∈ s, x ∈ interior (finite_domain (f j)) := by
      intro j hj
      exact hx j (Finset.mem_insert_of_mem hj)
    have htailEq :
        ∂ (fun y ↦ s.sum (fun j ↦ f j y))(x) = s.sum (fun j ↦ ∂ (f j)(x)) :=
      ih hconvex_s hx_s
    have htailConvex :
        is_convex_function (fun y ↦ s.sum (fun j ↦ f j y)) :=
      is_convex_function_finset_sumOn f x s hconvex_s hx_s
    have htailInterior :
        x ∈ interior (finite_domain (fun y ↦ s.sum (fun j ↦ f j y))) :=
      memInterior_finiteDomain_finset_sumOn f x s hconvex_s hx_s
    -- Rewrite the insert case as a binary sum and invoke the exact two-block rule.
    have hinsertSum :
        (fun y ↦ (insert i s).sum (fun j ↦ f j y)) =
          f i + fun y ↦ s.sum (fun j ↦ f j y) := by
      funext y
      simp [Finset.sum_insert, hi, Pi.add_apply]
    calc
      subdifferential (fun y ↦ (insert i s).sum (fun j ↦ f j y)) x
          = subdifferential (f i + fun y ↦ s.sum (fun j ↦ f j y)) x := by
              rw [hinsertSum]
      _ = subdifferential (f i) x + subdifferential (fun y ↦ s.sum (fun j ↦ f j y)) x := by
            exact subdifferential_add_eq_sum_subdifferential_at_commonInterior
              (f i) (fun y ↦ s.sum (fun j ↦ f j y)) x hconvex_i htailConvex hx_i htailInterior
      _ = subdifferential (f i) x + s.sum (fun j ↦ subdifferential (f j) x) := by
            rw [htailEq]
      _ = (insert i s).sum (fun j ↦ subdifferential (f j) x) := by
            simp [Finset.sum_insert, hi]

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type u} [Fintype ι]

/-- At a common interior point of the finite domains of a finite family of convex functions,
the subdifferential of their pointwise sum is the sum of their subdifferentials. -/
theorem subdifferential_finset_sum_eq_sum_subdifferential
    (f : ι → E → EReal) (x : E)
    (hconvex : ∀ i, is_convex_function (f i))
    (hx : x ∈ ⋂ i, interior (finite_domain (f i))) :
    ∂ (fun y ↦ ∑ i, f i y)(x) = ∑ i, ∂ f i(x) := by
  classical
  have hconvex_univ : ∀ i ∈ Finset.univ, is_convex_function (f i) := by
    intro i hi
    exact hconvex i
  have hx_univ : ∀ i ∈ Finset.univ, x ∈ interior (finite_domain (f i)) := by
    intro i hi
    exact (Set.mem_iInter.mp hx) i
  -- Specialize the finite-partial-sum theorem to the universal index set.
  simpa using
    subdifferential_finset_sum_eq_sum_subdifferential_sumOn
      (f := f) (x := x) (s := Finset.univ) hconvex_univ hx_univ

end

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every subgradient of the sum of two convex functions at a common interior finite-domain
point is a sum of subgradients of the two functions. -/
lemma mem_sum_subdifferential_of_mem_subdifferential_add
    {f₁ f₂ : E → EReal} {x : E}
    (hconvex₁ : is_convex_function f₁)
    (hconvex₂ : is_convex_function f₂)
    (hx₁ : x ∈ interior (finite_domain f₁))
    (hx₂ : x ∈ interior (finite_domain f₂))
    {g : Module.Dual ℝ E}
    (hg : g ∈ ∂(f₁ + f₂)(x)) :
    g ∈ ∂ f₁(x) + ∂ f₂(x) := by
  have hproper₁ : IsProperExtendedRealFunction f₁ :=
    properExtendedRealFunctionOfConvexInteriorFiniteDomain f₁ x hconvex₁ hx₁
  have hproper₂ : IsProperExtendedRealFunction f₂ :=
    properExtendedRealFunctionOfConvexInteriorFiniteDomain f₂ x hconvex₂ hx₂
  let hne₁ : ∀ y, f₁ y ≠ ⊥ := hproper₁.ne_bot
  let hne₂ : ∀ y, f₂ y ≠ ⊥ := hproper₂.ne_bot
  have hsumConvex : is_convex_function (f₁ + f₂) := by
    exact is_convex_function_pointwise_add hconvex₁ hconvex₂ hne₁ hne₂
  have hxSum : x ∈ interior (finite_domain (f₁ + f₂)) :=
    memInterior_finiteDomain_add_of_memInteriors hconvex₁ hconvex₂ hx₁ hx₂
  have hproperSum : IsProperExtendedRealFunction (f₁ + f₂) :=
    properExtendedRealFunctionOfConvexInteriorFiniteDomain (f₁ + f₂) x hsumConvex hxSum
  let hneSum : ∀ y, (f₁ + f₂) y ≠ ⊥ := hproperSum.ne_bot
  have hx₁_eff : x ∈ interior (effective_domain f₁) := by
    simpa [finite_domain_eq_effective_domain hne₁] using hx₁
  have hx₂_eff : x ∈ interior (effective_domain f₂) := by
    simpa [finite_domain_eq_effective_domain hne₂] using hx₂
  have hxSum_eff : x ∈ interior (effective_domain (f₁ + f₂)) := by
    simpa [finite_domain_eq_effective_domain hneSum] using hxSum
  let p₁ : E → ℝ := fun d ↦ (directional_derivative f₁ x d).toReal
  let p₂ : E → ℝ := fun d ↦ (directional_derivative f₂ x d).toReal
  obtain ⟨hp₁_hom, hp₁_add⟩ :=
    @directionalDerivativeToRealSublinear E _ _ f₁ hproper₁ x hconvex₁ hx₁_eff
  obtain ⟨hp₂_hom, hp₂_add⟩ :=
    @directionalDerivativeToRealSublinear E _ _ f₂ hproper₂ x hconvex₂ hx₂_eff
  have hg_dom : ∀ d : E, g d ≤ p₁ d + p₂ d := by
    intro d
    -- Compare the subgradient pairing for `f₁ + f₂` against the directional-derivative upper bound.
    have hpair :
        (g d : EReal) ≤ directional_derivative (f₁ + f₂) x d :=
      @subgradientPairing_leDirectionalDerivative E _ _ (f₁ + f₂) hproperSum x d
        hsumConvex hxSum_eff g hg
    have hsum_coe :
        directional_derivative (f₁ + f₂) x d =
          (((directional_derivative (f₁ + f₂) x d).toReal : ℝ) : EReal) := by
      exact @directionalDerivative_eq_coe_toReal_at_interior_point E _ _ (f₁ + f₂) hproperSum x d
        hsumConvex hxSum_eff
    have hdd_le :
        (directional_derivative (f₁ + f₂) x d).toReal ≤ p₁ d + p₂ d :=
      directionalDerivativeToReal_add_le_of_memInteriors hconvex₁ hconvex₂ hx₁ hx₂
    have hbound :
        (g d : EReal) ≤ (((p₁ d + p₂ d : ℝ) : ℝ) : EReal) := by
      rw [hsum_coe] at hpair
      exact hpair.trans (EReal.coe_le_coe hdd_le)
    exact EReal.coe_le_coe_iff.mp hbound
  obtain ⟨g₁, g₂, hg_eq, hg₁_le, hg₂_le⟩ :=
    exists_linearSplit_le_sublinearSum hp₁_hom hp₁_add hp₂_hom hp₂_add hg_dom
  have hg₁_sub : g₁ ∈ ∂ f₁(x) :=
    @dominatedLinearFunctional_memSubdifferential E _ _ f₁ hproper₁ x
      hconvex₁ hx₁_eff g₁ hg₁_le
  have hg₂_sub : g₂ ∈ ∂ f₂(x) :=
    @dominatedLinearFunctional_memSubdifferential E _ _ f₂ hproper₂ x
      hconvex₂ hx₂_eff g₂ hg₂_le
  rw [Set.mem_add]
  exact ⟨g₁, hg₁_sub, g₂, hg₂_sub, hg_eq.symm⟩

/-- At a common interior finite-domain point of two convex functions on a finite-dimensional
real normed space, the subdifferential of their sum is the sum of their subdifferentials. -/
theorem subdifferential_add_eq_sum_subdifferential_of_mem_interiors
    (f₁ f₂ : E → EReal) (x : E)
    (hconvex₁ : is_convex_function f₁)
    (hconvex₂ : is_convex_function f₂)
    (hx₁ : x ∈ interior (finite_domain f₁))
    (hx₂ : x ∈ interior (finite_domain f₂)) :
    ∂ (f₁ + f₂)(x) = ∂ f₁(x) + ∂ f₂(x) := by
  apply Set.Subset.antisymm
  · -- The reverse inclusion is the Hahn-Banach splitting step packaged below.
    intro g hg
    exact mem_sum_subdifferential_of_mem_subdifferential_add hconvex₁ hconvex₂ hx₁ hx₂ hg
  · -- The easy inclusion is the weak sum rule from part (1).
    exact sum_subdifferential_subset_subdifferential_add f₁ f₂ x

/-- If two proper convex extended-real-valued functions have a common point in the interiors
of their effective domains, the subdifferential of their pointwise sum is the sum of their
subdifferentials. -/
theorem subdifferential_add_eq_sum_subdifferential_of_proper_convex
    (f₁ f₂ : E → EReal) [IsProperExtendedRealFunction f₁] [IsProperExtendedRealFunction f₂] (x : E)
    (hconvex₁ : is_convex_function f₁)
    (hconvex₂ : is_convex_function f₂)
    (hx₁ : x ∈ interior (effective_domain f₁))
    (hx₂ : x ∈ interior (effective_domain f₂)) :
    ∂ (f₁ + f₂)(x) = ∂ f₁(x) + ∂ f₂(x) := by
  let h_ne_bot₁ : ∀ y, f₁ y ≠ ⊥ := IsProperExtendedRealFunction.ne_bot
  let h_ne_bot₂ : ∀ y, f₂ y ≠ ⊥ := IsProperExtendedRealFunction.ne_bot
  simpa [finite_domain_eq_effective_domain h_ne_bot₁,
    finite_domain_eq_effective_domain h_ne_bot₂] using
    subdifferential_add_eq_sum_subdifferential_of_mem_interiors f₁ f₂ x hconvex₁ hconvex₂
      (by
        simpa [finite_domain_eq_effective_domain h_ne_bot₁]
          using hx₁)
      (by
        simpa [finite_domain_eq_effective_domain h_ne_bot₂]
          using hx₂)

section

variable {ι : Type v} [Fintype ι]

open Bornology

omit [FiniteDimensional ℝ E] in
/-- Subtracting a real linear functional leaves the intrinsic interior of the effective domain
unchanged. -/
private theorem intrinsicInterior_effectiveDomain_sub_pairing_eq
    (h : E → EReal) (η : Module.Dual ℝ E) :
    intrinsicInterior ℝ (effective_domain (fun z ↦ h z - (η z : EReal))) =
      intrinsicInterior ℝ (effective_domain h) := by
  rw [effectiveDomain_sub_pairing_eq]

/-- The infimum of the sums of two function values at pairs of points with a prescribed
displacement. -/
private noncomputable def zeroCaseValue
    (h₁ h₂ : E → EReal) : E → EReal :=
  fun d ↦ sInf (Set.range (fun u : E ↦ h₁ u + h₂ (u + d)))

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A pair of effective-domain points with displacement d places d in the effective domain of the
displacement infimum. -/
private theorem mem_effectiveDomain_zeroCaseValue_of_mem_domains
    (h₁ h₂ : E → EReal)
    {u d : E} (hu₁ : u ∈ effective_domain h₁) (hu₂ : u + d ∈ effective_domain h₂) :
    d ∈ effective_domain (zeroCaseValue h₁ h₂) := by
  rw [mem_effective_domain]
  have hu₁_top : h₁ u ≠ ⊤ := lt_top_iff_ne_top.mp hu₁
  have hu₂_top : h₂ (u + d) ≠ ⊤ := lt_top_iff_ne_top.mp hu₂
  by_cases hbot₁ : h₁ u = ⊥
  · exact lt_of_le_of_lt (sInf_le ⟨u, rfl⟩) <| by simp [hbot₁]
  · by_cases hbot₂ : h₂ (u + d) = ⊥
    · exact lt_of_le_of_lt (sInf_le ⟨u, rfl⟩) <| by simp [hbot₂]
    · refine lt_of_le_of_lt (sInf_le ⟨u, rfl⟩) ?_
      exact
        lt_top_iff_ne_top.mpr <|
          (EReal.add_ne_top_iff_ne_top₂ hbot₁ hbot₂).mpr
            ⟨hu₁_top, hu₂_top⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- If the first function attains bottom, its displacement infimum with any second function is
identically bottom. -/
private theorem zeroCaseValue_eq_bot_of_exists_eq_bot_left
    (h₁ h₂ : E → EReal) (hbot : ∃ u : E, h₁ u = ⊥) :
    zeroCaseValue h₁ h₂ = fun _ : E ↦ (⊥ : EReal) := by
  rcases hbot with ⟨u, hu⟩
  funext d
  apply le_antisymm
  · -- A single `⊥` witness on the left forces every fiber infimum to be `⊥`.
    simpa [zeroCaseValue, hu] using
      (sInf_le ⟨u, rfl⟩ : zeroCaseValue h₁ h₂ d ≤ h₁ u + h₂ (u + d))
  · exact (bot_le : (⊥ : EReal) ≤ zeroCaseValue h₁ h₂ d)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- If the second function attains bottom, its displacement infimum with any first function is
identically bottom. -/
private theorem zeroCaseValue_eq_bot_of_exists_eq_bot_right
    (h₁ h₂ : E → EReal) (hbot : ∃ v : E, h₂ v = ⊥) :
    zeroCaseValue h₁ h₂ = fun _ : E ↦ (⊥ : EReal) := by
  rcases hbot with ⟨v, hv⟩
  funext d
  apply le_antisymm
  · -- Choose the fiber point `u = v - d` so that the right summand evaluates at the `⊥` point.
    simpa [zeroCaseValue, hv, sub_eq_add_neg, add_assoc] using
      (sInf_le ⟨v - d, by abel⟩ :
        zeroCaseValue h₁ h₂ d ≤ h₁ (v - d) + h₂ ((v - d) + d))
  · exact (bot_le : (⊥ : EReal) ≤ zeroCaseValue h₁ h₂ d)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- For functions that avoid bottom, the effective domain of the displacement infimum consists
exactly of displacements between their effective-domain points. -/
private theorem mem_effectiveDomain_zeroCaseValue_iff_exists
    (h₁ h₂ : E → EReal) (h_ne_bot₁ : ∀ y : E, h₁ y ≠ ⊥) (h_ne_bot₂ : ∀ y : E, h₂ y ≠ ⊥)
    {d : E} :
    d ∈ effective_domain (zeroCaseValue h₁ h₂) ↔
      ∃ u : E, u ∈ effective_domain h₁ ∧ u + d ∈ effective_domain h₂ := by
  constructor
  · intro hd
    rw [mem_effective_domain] at hd
    rcases exists_lt_of_csInf_lt (Set.range_nonempty (fun u : E ↦ h₁ u + h₂ (u + d))) hd with
      ⟨a, ⟨u, rfl⟩, hau⟩
    have hsum_ne_top : h₁ u + h₂ (u + d) ≠ ⊤ := lt_top_iff_ne_top.mp hau
    have hsplit :
        h₁ u ≠ ⊤ ∧ h₂ (u + d) ≠ ⊤ :=
      (EReal.add_ne_top_iff_ne_top₂ (h_ne_bot₁ u) (h_ne_bot₂ (u + d))).mp hsum_ne_top
    exact ⟨u, lt_top_iff_ne_top.mpr hsplit.1, lt_top_iff_ne_top.mpr hsplit.2⟩
  · rintro ⟨u, hu₁, hu₂⟩
    exact mem_effectiveDomain_zeroCaseValue_of_mem_domains h₁ h₂ hu₁ hu₂

omit [FiniteDimensional ℝ E] in
/-- The displacement infimum of two convex extended-real-valued functions that avoid bottom is
convex. -/
private theorem zeroCaseValue_isConvex
    (h₁ h₂ : E → EReal) (h_ne_bot₁ : ∀ y : E, h₁ y ≠ ⊥) (h_ne_bot₂ : ∀ y : E, h₂ y ≠ ⊥)
    (hconvex₁ : is_convex_function h₁) (hconvex₂ : is_convex_function h₂) :
    is_convex_function (zeroCaseValue h₁ h₂) := by
  let K : E × E → EReal := fun p ↦ h₁ p.2 + h₂ (p.2 + p.1)
  have hSecond : is_convex_function (fun p : E × E ↦ h₁ p.2) := by
    simpa using
      is_convex_function_precompose_linearMap_add
        hconvex₁
        (LinearMap.snd ℝ E E)
        (0 : E)
  have hSum : is_convex_function (fun p : E × E ↦ h₂ (p.2 + p.1)) := by
    simpa [add_comm] using
      is_convex_function_precompose_linearMap_add
        hconvex₂
        (LinearMap.snd ℝ E E + LinearMap.fst ℝ E E)
        (0 : E)
  have hKernel : is_convex_function K := by
    simpa [K] using
      is_convex_function_pointwise_add
        hSecond hSum
        (fun p ↦ h_ne_bot₁ p.2)
        (fun p ↦ h_ne_bot₂ (p.2 + p.1))
  simpa [zeroCaseValue, K] using
    partial_infimum_is_convex_function hKernel

omit [FiniteDimensional ℝ E] in
/-- At a point with zero subgradient of the sum, the displacement infimum at zero equals the sum
of the function values. -/
private theorem zeroCaseValue_zero_eq_sumAtPoint
    (h₁ h₂ : E → EReal) (x : E)
    (hzero : (0 : Module.Dual ℝ E) ∈ ∂(h₁ + h₂)(x)) :
    zeroCaseValue h₁ h₂ (0 : E) = h₁ x + h₂ x := by
  rw [mem_subdifferential, is_subgradient_at_iff_forall_mem_effective_domain] at hzero
  rcases hzero with ⟨hx_sum, hsupport⟩
  apply le_antisymm
  · -- The base point `u = x` is one feasible witness in the origin fiber.
    simpa [zeroCaseValue] using (sInf_le ⟨x, by simp⟩ :
      zeroCaseValue h₁ h₂ (0 : E) ≤ h₁ x + h₂ (x + 0))
  · refine le_sInf ?_
    rintro _ ⟨u, rfl⟩
    by_cases hu_top : h₁ u + h₂ u = ⊤
    · -- If the fiber value is `⊤`, the lower bound is automatic.
      simp [hu_top]
    · have hu_sum : u ∈ effective_domain (h₁ + h₂) :=
        lt_top_iff_ne_top.mpr hu_top
      simpa [Pi.add_apply] using hsupport u hu_sum

/-- If the intrinsic interiors of two effective domains intersect, zero belongs to the intrinsic
interior of the effective domain of their displacement infimum. -/
private theorem zero_mem_intrinsicInterior_effectiveDomain_zeroCaseValue
    (h₁ h₂ : E → EReal)
    (hqual :
      (intrinsicInterior ℝ (effective_domain h₁) ∩
        intrinsicInterior ℝ (effective_domain h₂)).Nonempty) :
    (0 : E) ∈ intrinsicInterior ℝ (effective_domain (zeroCaseValue h₁ h₂)) := by
  by_cases hbot₁ : ∃ y : E, h₁ y = ⊥
  · -- A `⊥` value on the left collapses the value function to `⊥`, so the effective domain is
    simp [zeroCaseValue_eq_bot_of_exists_eq_bot_left h₁ h₂ hbot₁, effective_domain]
  by_cases hbot₂ : ∃ y : E, h₂ y = ⊥
  · -- The symmetric `⊥` case on the right is identical.
    simp [zeroCaseValue_eq_bot_of_exists_eq_bot_right h₁ h₂ hbot₂, effective_domain]
  have h_ne_bot₁ : ∀ y : E, h₁ y ≠ ⊥ := by
    intro y hy
    exact hbot₁ ⟨y, hy⟩
  have h_ne_bot₂ : ∀ y : E, h₂ y ≠ ⊥ := by
    intro y hy
    exact hbot₂ ⟨y, hy⟩
  rcases hqual with ⟨x₀, hx₀₁, hx₀₂⟩
  have hxdom₁ : x₀ ∈ effective_domain h₁ := intrinsicInterior_subset hx₀₁
  have hxdom₂ : x₀ ∈ effective_domain h₂ := intrinsicInterior_subset hx₀₂
  let D : Set E := effective_domain (zeroCaseValue h₁ h₂)
  let P₁ : Submodule ℝ E := (affineSpan ℝ (effective_domain h₁)).direction
  let P₂ : Submodule ℝ E := (affineSpan ℝ (effective_domain h₂)).direction
  let U₁ : Set P₁ := {v : P₁ | x₀ + (v : E) ∈ effective_domain h₁}
  let U₂ : Set P₂ := {v : P₂ | x₀ + (v : E) ∈ effective_domain h₂}
  have hU₁_zero : (0 : P₁) ∈ interior U₁ := by
    simpa [U₁, P₁] using translatedEffectiveDomainZero_mem_interior h₁ x₀ hx₀₁
  have hU₂_zero : (0 : P₂) ∈ interior U₂ := by
    simpa [U₂, P₂] using translatedEffectiveDomainZero_mem_interior h₂ x₀ hx₀₂
  let diffLinear : P₁ × P₂ →ₗ[ℝ] E :=
    { toFun := fun p ↦ (p.2 : E) - (p.1 : E)
      map_add' := by
        intro p q
        simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
      map_smul' := by
        intro a p
        simp [sub_eq_add_neg] }
  let W : Submodule ℝ E := LinearMap.range diffLinear
  let diffToRange : P₁ × P₂ →ₗ[ℝ] W := diffLinear.rangeRestrict
  let U : Set (P₁ × P₂) := U₁ ×ˢ U₂
  have hU_zero : (0 : P₁ × P₂) ∈ interior U := by
    rw [show U = U₁ ×ˢ U₂ by rfl, interior_prod_eq]
    exact ⟨hU₁_zero, hU₂_zero⟩
  have hImage_subset :
      diffToRange '' U ⊆ ((↑) ⁻¹' D : Set W) := by
    intro w hw
    rcases hw with ⟨p, hp, rfl⟩
    rcases hp with ⟨hp₁, hp₂⟩
    refine
      mem_effectiveDomain_zeroCaseValue_of_mem_domains h₁ h₂
        (u := x₀ + (p.1 : E)) (d := (p.2 : E) - (p.1 : E)) ?_ ?_
    · simpa [U₁] using hp₁
    · simpa [U₂, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hp₂
  have hDiffOpen : IsOpenMap diffToRange :=
    diffToRange.isOpenMap_of_finiteDimensional (LinearMap.surjective_rangeRestrict diffLinear)
  let O : Set W := diffToRange '' interior U
  have hO_zero : (0 : W) ∈ O := by
    refine ⟨0, hU_zero, ?_⟩
    simp [diffToRange, diffLinear]
  have hO_open : IsOpen O := by
    exact hDiffOpen _ isOpen_interior
  have hO_subset : O ⊆ ((↑) ⁻¹' D : Set W) := by
    intro w hw
    rcases hw with ⟨p, hp, rfl⟩
    exact hImage_subset ⟨p, interior_subset hp, rfl⟩
  have hW_zero : (0 : W) ∈ interior ((↑) ⁻¹' D : Set W) := by
    exact hO_open.mem_nhds hO_zero |> mem_interior_iff_mem_nhds.2 |> interior_mono hO_subset
  have hpreimage_span_top : Submodule.span ℝ (((↑) ⁻¹' D : Set W)) = ⊤ := by
    apply Submodule.eq_top_of_nonempty_interior'
    exact ⟨0, interior_mono (show (((↑) ⁻¹' D : Set W)) ⊆ (Submodule.span ℝ (((↑) ⁻¹' D : Set W)) : Set W) from
      Submodule.subset_span) hW_zero⟩
  have hDomain_subset_W : D ⊆ (W : Set E) := by
    intro d hd
    rcases (mem_effectiveDomain_zeroCaseValue_iff_exists h₁ h₂ h_ne_bot₁ h_ne_bot₂).1 hd with
      ⟨u, hu₁, hu₂⟩
    have hu₁_aff : u ∈ affineSpan ℝ (effective_domain h₁) :=
      subset_affineSpan ℝ (effective_domain h₁) hu₁
    have hx₀_aff₁ : x₀ ∈ affineSpan ℝ (effective_domain h₁) :=
      subset_affineSpan ℝ (effective_domain h₁) hxdom₁
    have hu₂_aff : u + d ∈ affineSpan ℝ (effective_domain h₂) :=
      subset_affineSpan ℝ (effective_domain h₂) hu₂
    have hx₀_aff₂ : x₀ ∈ affineSpan ℝ (effective_domain h₂) :=
      subset_affineSpan ℝ (effective_domain h₂) hxdom₂
    refine ⟨⟨⟨u - x₀, by
      simpa [P₁] using
        (affineSpan ℝ (effective_domain h₁)).vsub_mem_direction hu₁_aff hx₀_aff₁⟩,
      ⟨u + d - x₀, by
        simpa [P₂] using
          (affineSpan ℝ (effective_domain h₂)).vsub_mem_direction hu₂_aff hx₀_aff₂⟩⟩, ?_⟩
    simp [diffLinear, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  have himage_preimage :
      (Submodule.subtype W) '' (((↑) ⁻¹' D : Set W)) = D := by
    ext d
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa using hw
    · intro hd
      exact ⟨⟨d, hDomain_subset_W hd⟩, hd, rfl⟩
  have hspan_D : Submodule.span ℝ D = W := by
    calc
      Submodule.span ℝ D =
          Submodule.map (Submodule.subtype W) (Submodule.span ℝ (((↑) ⁻¹' D : Set W))) := by
            rw [Submodule.map_span, himage_preimage]
      _ = Submodule.map (Submodule.subtype W) ⊤ := by rw [hpreimage_span_top]
      _ = W := by simp
  have hzero_mem_D : (0 : E) ∈ D := by
    simpa [D] using
      (mem_effectiveDomain_zeroCaseValue_of_mem_domains h₁ h₂ (u := x₀) (d := 0) hxdom₁
        (by simpa using hxdom₂))
  have hD_le : affineSpan ℝ D ≤ W.toAffineSubspace := by
    simpa [hspan_D] using (affineSpan_le_toAffineSubspace_span (k := ℝ) (s := D))
  have hW_le : W.toAffineSubspace ≤ affineSpan ℝ D := by
    intro x hx
    have hvectorSpan_D :
        vectorSpan ℝ D = Submodule.span ℝ D := by
      simpa using
        (vectorSpan_eq_span_vsub_set_right (k := ℝ) (s := D) hzero_mem_D)
    have hvec : x ∈ vectorSpan ℝ D := by
      rw [hvectorSpan_D, hspan_D]
      simpa [Submodule.mem_toAffineSubspace] using hx
    have hzero_aff : (0 : E) ∈ affineSpan ℝ D := mem_affineSpan ℝ hzero_mem_D
    simpa using
      vadd_mem_affineSpan_of_mem_affineSpan_of_mem_vectorSpan (s := D) hzero_aff hvec
  have hspan_D_aff : affineSpan ℝ D = W.toAffineSubspace :=
    le_antisymm hD_le hW_le
  rw [mem_intrinsicInterior, hspan_D_aff]
  refine ⟨⟨(0 : E), by simp [Submodule.mem_toAffineSubspace]⟩, ?_, rfl⟩
  simpa [D, Submodule.mem_toAffineSubspace] using! hW_zero

omit [FiniteDimensional ℝ E] in
/-- A subgradient of the displacement infimum at zero yields opposite subgradients of the two
functions at any pair attaining its zero value. -/
private theorem split_subgradients_of_mem_zeroCaseValue_subdifferential
    (h₁ h₂ : E → EReal) (x : E) (η : Module.Dual ℝ E)
    (h_ne_bot₁ : ∀ y : E, h₁ y ≠ ⊥) (h_ne_bot₂ : ∀ y : E, h₂ y ≠ ⊥)
    (hx₁ : x ∈ effective_domain h₁) (hx₂ : x ∈ effective_domain h₂)
    (hvalue : zeroCaseValue h₁ h₂ (0 : E) = h₁ x + h₂ x)
    (hη : η ∈ subdifferential (zeroCaseValue h₁ h₂) (0 : E)) :
    -η ∈ ∂ h₁(x) ∧ η ∈ ∂ h₂(x) := by
  rw [mem_subdifferential, is_subgradient_at_iff_forall_mem_effective_domain] at hη
  rcases hη with ⟨hzero_dom, hη_support⟩
  let _ := hzero_dom
  have hx₁_top : h₁ x ≠ ⊤ := lt_top_iff_ne_top.mp hx₁
  have hx₂_top : h₂ x ≠ ⊤ := lt_top_iff_ne_top.mp hx₂
  have hx₁_eq : h₁ x = (((h₁ x).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal hx₁_top (h_ne_bot₁ x)).symm
  have hx₂_eq : h₂ x = (((h₂ x).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal hx₂_top (h_ne_bot₂ x)).symm
  constructor
  · -- Test the value-function support inequality on the witness `u = y`, `d = x - y`.
    rw [mem_subdifferential, is_subgradient_at_iff_forall_mem_effective_domain]
    refine ⟨hx₁, ?_⟩
    intro y hy
    let d : E := x - y
    have hyx : y + d ∈ effective_domain h₂ := by
      simpa [d, sub_eq_add_neg, add_assoc] using hx₂
    have hd : d ∈ effective_domain (zeroCaseValue h₁ h₂) := by
      simpa [d, sub_eq_add_neg, add_assoc] using
        (mem_effectiveDomain_zeroCaseValue_of_mem_domains
          h₁ h₂ hy hyx)
    have hlower :
        h₁ x + h₂ x + (η (d - 0) : EReal) ≤ zeroCaseValue h₁ h₂ d := by
      simpa [hvalue] using hη_support d hd
    have hupper : zeroCaseValue h₁ h₂ d ≤ h₁ y + h₂ x := by
      simpa [zeroCaseValue, d, sub_eq_add_neg, add_assoc] using
        (sInf_le ⟨y, rfl⟩ : zeroCaseValue h₁ h₂ d ≤ h₁ y + h₂ (y + d))
    have hcombined : h₁ x + h₂ x + (η (x - y) : EReal) ≤ h₁ y + h₂ x := by
      simpa [d] using hlower.trans hupper
    have hcancel :
        h₁ x + (η (x - y) : EReal) ≤ h₁ y := by
      have hshifted :
          h₁ x + (η (x - y) : EReal) + h₂ x ≤ h₁ y + h₂ x := by
        simpa [add_assoc, add_left_comm, add_comm] using hcombined
      have hrewritten :
          (h₁ x + (η (x - y) : EReal)) + (((h₂ x).toReal : ℝ) : EReal) ≤
            h₁ y + (((h₂ x).toReal : ℝ) : EReal) := by
        rw [hx₂_eq] at hshifted
        exact hshifted
      exact (EReal.addLECancellable_coe ((h₂ x).toReal)).add_le_add_iff_right.mp hrewritten
    simpa [sub_eq_add_neg, map_neg, add_assoc, add_left_comm, add_comm] using hcancel
  · -- Test the value-function support inequality on the witness `u = x`, `d = y - x`.
    rw [mem_subdifferential, is_subgradient_at_iff_forall_mem_effective_domain]
    refine ⟨hx₂, ?_⟩
    intro y hy
    let d : E := y - x
    have hxy : x + d ∈ effective_domain h₂ := by
      simpa [d, sub_eq_add_neg, add_assoc] using hy
    have hd : d ∈ effective_domain (zeroCaseValue h₁ h₂) := by
      simpa [d, sub_eq_add_neg, add_assoc] using
        (mem_effectiveDomain_zeroCaseValue_of_mem_domains
          h₁ h₂ hx₁ hxy)
    have hlower :
        h₁ x + h₂ x + (η (d - 0) : EReal) ≤ zeroCaseValue h₁ h₂ d := by
      simpa [hvalue] using hη_support d hd
    have hupper : zeroCaseValue h₁ h₂ d ≤ h₁ x + h₂ y := by
      simpa [zeroCaseValue, d, sub_eq_add_neg, add_assoc] using
        (sInf_le ⟨x, rfl⟩ : zeroCaseValue h₁ h₂ d ≤ h₁ x + h₂ (x + d))
    have hcombined : h₁ x + h₂ x + (η (y - x) : EReal) ≤ h₁ x + h₂ y := by
      simpa [d] using hlower.trans hupper
    have hcancel :
        h₂ x + (η (y - x) : EReal) ≤ h₂ y := by
      have hshifted :
          h₂ x + (η (y - x) : EReal) + h₁ x ≤ h₂ y + h₁ x := by
        simpa [add_assoc, add_left_comm, add_comm] using hcombined
      have hrewritten :
          (h₂ x + (η (y - x) : EReal)) + (((h₁ x).toReal : ℝ) : EReal) ≤
            h₂ y + (((h₁ x).toReal : ℝ) : EReal) := by
        rw [hx₁_eq] at hshifted
        exact hshifted
      exact (EReal.addLECancellable_coe ((h₁ x).toReal)).add_le_add_iff_right.mp hrewritten
    simpa [add_assoc, add_left_comm, add_comm] using hcancel

/-- For two convex functions that avoid bottom and have intersecting intrinsic interiors of their
effective domains, a zero subgradient of their sum admits opposite subgradients of the
summands. -/
private theorem exists_split_subgradients_of_zero_mem_sum_underQualification
    (h₁ h₂ : E → EReal) (x : E)
    (h_ne_bot₁ : ∀ y : E, h₁ y ≠ ⊥) (h_ne_bot₂ : ∀ y : E, h₂ y ≠ ⊥)
    (hconvex₁ : is_convex_function h₁) (hconvex₂ : is_convex_function h₂)
    (hqual :
      (intrinsicInterior ℝ (effective_domain h₁) ∩
        intrinsicInterior ℝ (effective_domain h₂)).Nonempty)
    (hzero : (0 : Module.Dual ℝ E) ∈ ∂ (h₁ + h₂)(x)) :
    ∃ η : Module.Dual ℝ E, η ∈ ∂ h₁(x) ∧ -η ∈ ∂ h₂(x) := by
  rw [mem_subdifferential, is_subgradient_at_iff_forall_mem_effective_domain] at hzero
  rcases hzero with ⟨hx_sum, hzero_support⟩
  let _ := hzero_support
  have hx_sum_ne_top : h₁ x + h₂ x ≠ ⊤ := lt_top_iff_ne_top.mp hx_sum
  have hx_split :
      h₁ x ≠ ⊤ ∧ h₂ x ≠ ⊤ :=
    (EReal.add_ne_top_iff_ne_top₂ (h_ne_bot₁ x) (h_ne_bot₂ x)).mp hx_sum_ne_top
  have hx₁ : x ∈ effective_domain h₁ :=
    lt_top_iff_ne_top.mpr hx_split.1
  have hx₂ : x ∈ effective_domain h₂ :=
    lt_top_iff_ne_top.mpr hx_split.2
  have hψ_convex :
      is_convex_function (zeroCaseValue h₁ h₂) :=
    zeroCaseValue_isConvex
      h₁ h₂ h_ne_bot₁ h_ne_bot₂ hconvex₁ hconvex₂
  have hψ_zero :
      zeroCaseValue h₁ h₂ (0 : E) = h₁ x + h₂ x :=
    zeroCaseValue_zero_eq_sumAtPoint
      h₁ h₂ x
      (by
        rw [mem_subdifferential, is_subgradient_at_iff_forall_mem_effective_domain]
        exact ⟨hx_sum, hzero_support⟩)
  have hψ_ri :
      (0 : E) ∈ intrinsicInterior ℝ (effective_domain (zeroCaseValue h₁ h₂)) :=
    zero_mem_intrinsicInterior_effectiveDomain_zeroCaseValue
      h₁ h₂ hqual
  rcases subdifferential_nonempty_at_relativeInterior_point
      (zeroCaseValue h₁ h₂) (0 : E) hψ_convex hψ_ri with
    ⟨η, hη⟩
  have hsplit :
      -η ∈ ∂ h₁(x) ∧ η ∈ ∂ h₂(x) :=
    split_subgradients_of_mem_zeroCaseValue_subdifferential
      h₁ h₂ x η h_ne_bot₁ h_ne_bot₂ hx₁ hx₂ hψ_zero hη
  rcases hsplit with ⟨hminusη, hη₂⟩
  refine ⟨-η, ?_, ?_⟩
  · simpa using hminusη
  · simpa using hη₂

/-- Under a common intrinsic-interior qualification, every subgradient of the sum of two convex
functions that avoid bottom is a sum of subgradients of the summands. -/
private theorem mem_sum_subdifferential_of_mem_subdifferential_add_underQualification
    (f₁ f₂ : E → EReal) (x : E) (g : Module.Dual ℝ E)
    (h_ne_bot₁ : ∀ y : E, f₁ y ≠ ⊥) (h_ne_bot₂ : ∀ y : E, f₂ y ≠ ⊥)
    (hconvex₁ : is_convex_function f₁) (hconvex₂ : is_convex_function f₂)
    (hqual :
      (intrinsicInterior ℝ (effective_domain f₁) ∩
        intrinsicInterior ℝ (effective_domain f₂)).Nonempty)
    (hg : g ∈ ∂ (f₁ + f₂)(x)) :
    g ∈ ∂ f₁(x) + ∂ f₂(x) := by
  have hshift_ne_bot₁ : ∀ y : E, (fun z ↦ f₁ z - (g z : EReal)) y ≠ ⊥ := by
    exact sub_pairing_neBot f₁ g h_ne_bot₁
  have hshift_convex₁ : is_convex_function (fun z ↦ f₁ z - (g z : EReal)) := by
    exact is_convex_function_sub_pairing f₁ g hconvex₁ h_ne_bot₁
  have hqual_shift :
      (intrinsicInterior ℝ (effective_domain (fun z ↦ f₁ z - (g z : EReal))) ∩
        intrinsicInterior ℝ (effective_domain f₂)).Nonempty := by
    simpa [intrinsicInterior_effectiveDomain_sub_pairing_eq f₁ g] using hqual
  have hzero :
      (0 : Module.Dual ℝ E) ∈ ∂ ((fun z ↦ f₁ z - (g z : EReal)) + f₂)(x) := by
    have hshift_fun :
        (fun z ↦ f₁ z + f₂ z - (g z : EReal)) =
          ((fun z ↦ f₁ z - (g z : EReal)) + f₂) := by
      funext z
      simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    have hshifted :
        (0 : Module.Dual ℝ E) ∈ ∂ (fun z ↦ (f₁ z + f₂ z) - (g z : EReal))(x) := by
      exact
        (mem_subdifferential_sub_pairing_iff
          (fun z ↦ f₁ z + f₂ z) g (0 : Module.Dual ℝ E) x).2
          (by simpa [Pi.add_apply] using! hg)
    simpa [hshift_fun] using hshifted
  rcases exists_split_subgradients_of_zero_mem_sum_underQualification
      (fun z ↦ f₁ z - (g z : EReal)) f₂ x
      hshift_ne_bot₁ h_ne_bot₂ hshift_convex₁ hconvex₂ hqual_shift hzero with
    ⟨η, hη, hminusη⟩
  have hη_unshifted : η + g ∈ ∂ f₁(x) := by
    exact
      (mem_subdifferential_sub_pairing_iff f₁ g η x).1 hη
  rw [Set.mem_add]
  refine ⟨η + g, hη_unshifted, -η, hminusη, ?_⟩
  ext v
  simp [add_comm, add_assoc]

/-- For two convex functions that avoid bottom and have intersecting intrinsic interiors of their
effective domains, the subdifferential of their sum is the Minkowski sum of their
subdifferentials. -/
theorem Subdifferential.add_eq_of_intrinsicInterior
    (f₁ f₂ : E → EReal) (x : E)
    (h_ne_bot₁ : ∀ y : E, f₁ y ≠ ⊥) (h_ne_bot₂ : ∀ y : E, f₂ y ≠ ⊥)
    (hconvex₁ : is_convex_function f₁) (hconvex₂ : is_convex_function f₂)
    (hqual :
      (intrinsicInterior ℝ (effective_domain f₁) ∩
        intrinsicInterior ℝ (effective_domain f₂)).Nonempty) :
    ∂ (f₁ + f₂)(x) = ∂ f₁(x) + ∂ f₂(x) := by
  apply Set.Subset.antisymm
  · intro g hg
    exact
      mem_sum_subdifferential_of_mem_subdifferential_add_underQualification
        f₁ f₂ x g h_ne_bot₁ h_ne_bot₂ hconvex₁ hconvex₂ hqual hg
  · exact sum_subdifferential_subset_subdifferential_add f₁ f₂ x

omit [Fintype ι] in
/-- For a finite set of convex functions that avoid bottom and share an intrinsic-interior
effective-domain point, the subdifferential of their sum is the sum of their subdifferentials. -/
theorem Subdifferential.finset_sum_eq_of_intrinsicInterior
    (f : ι → E → EReal) (x : E) (s : Finset ι)
    (h_ne_bot : ∀ i ∈ s, ∀ y : E, f i y ≠ ⊥)
    (hconvex : ∀ i ∈ s, is_convex_function (f i))
    (hqual : (⋂ i ∈ s, intrinsicInterior ℝ (effective_domain (f i))).Nonempty) :
    ∂ (fun y ↦ s.sum (fun i ↦ f i y))(x) = s.sum (fun i ↦ ∂ (f i)(x)) := by
  classical
  revert h_ne_bot hconvex hqual
  refine Finset.induction_on s ?_ ?_
  · intro h_ne_bot hconvex hqual
    ext g
    simp [subdifferential_zero (E := E) (x := x)]
  · intro i s hi ih h_ne_bot hconvex hqual
    have h_ne_bot_i : ∀ y : E, f i y ≠ ⊥ := by
      intro y
      exact h_ne_bot i (Finset.mem_insert_self i s) y
    have h_ne_bot_s : ∀ j ∈ s, ∀ y : E, f j y ≠ ⊥ := by
      intro j hj y
      exact h_ne_bot j (Finset.mem_insert_of_mem hj) y
    have hconvex_i : is_convex_function (f i) := hconvex i (Finset.mem_insert_self i s)
    have hconvex_s : ∀ j ∈ s, is_convex_function (f j) := by
      intro j hj
      exact hconvex j (Finset.mem_insert_of_mem hj)
    rcases hqual with ⟨x₀, hx₀⟩
    have hx₀_all : ∀ j ∈ insert i s, x₀ ∈ intrinsicInterior ℝ (effective_domain (f j)) := by
      simpa [Set.mem_iInter] using hx₀
    have hx₀_tail :
        x₀ ∈ intrinsicInterior ℝ (effective_domain (fun y ↦ s.sum (fun j ↦ f j y))) := by
      have hx₀_inter :
          x₀ ∈ intrinsicInterior ℝ (⋂ j ∈ s, effective_domain (f j)) :=
        mem_intrinsicInterior_iInter_finset_of_forall
          (fun j ↦ effective_domain (f j)) s
          (fun j hj ↦ hx₀_all j (Finset.mem_insert_of_mem hj))
      simpa [effectiveDomain_finset_sumOn_eq_iInter_of_forall_neBot f s h_ne_bot_s]
        using hx₀_inter
    have hqual_pair :
        (intrinsicInterior ℝ (effective_domain (f i)) ∩
          intrinsicInterior ℝ
            (effective_domain (fun y ↦ s.sum (fun j ↦ f j y)))).Nonempty := by
      exact ⟨x₀, hx₀_all i (Finset.mem_insert_self i s), hx₀_tail⟩
    have htailEq :
        ∂ (fun y ↦ s.sum (fun j ↦ f j y))(x) = s.sum (fun j ↦ ∂ (f j)(x)) :=
      ih h_ne_bot_s hconvex_s
        (by
          refine ⟨x₀, ?_⟩
          rw [Set.mem_iInter]
          intro j
          rw [Set.mem_iInter]
          intro hj
          exact hx₀_all j (Finset.mem_insert_of_mem hj))
    have htailConvex :
        is_convex_function (fun y ↦ s.sum (fun j ↦ f j y)) := by
      simpa using
        is_convex_function_finset_nonneg_weighted_sum s hconvex_s h_ne_bot_s (fun _ ↦ 1)
    have htail_ne_bot :
        ∀ y : E, (fun z ↦ s.sum (fun j ↦ f j z)) y ≠ ⊥ := by
      intro y
      exact finset_sum_ne_bot_of_forall_neBot f s h_ne_bot_s y
    have hinsertSum :
        (fun y ↦ (insert i s).sum (fun j ↦ f j y)) =
          f i + fun y ↦ s.sum (fun j ↦ f j y) := by
      funext y
      simp [Finset.sum_insert, hi, Pi.add_apply]
    calc
      subdifferential (fun y ↦ (insert i s).sum (fun j ↦ f j y)) x
          = subdifferential (f i + fun y ↦ s.sum (fun j ↦ f j y)) x := by
              rw [hinsertSum]
      _ = subdifferential (f i) x +
            subdifferential (fun y ↦ s.sum (fun j ↦ f j y)) x := by
            exact
              Subdifferential.add_eq_of_intrinsicInterior
                (f i) (fun y ↦ s.sum (fun j ↦ f j y)) x
                h_ne_bot_i htail_ne_bot hconvex_i htailConvex hqual_pair
      _ = subdifferential (f i) x + s.sum (fun j ↦ subdifferential (f j) x) := by
            rw [htailEq]
      _ = (insert i s).sum (fun j ↦ subdifferential (f j) x) := by
            simp [Finset.sum_insert, hi]

/-- For a finite family of convex functions that avoid bottom and share an intrinsic-interior
effective-domain point, the subdifferential of their sum is the sum of their subdifferentials. -/
theorem Subdifferential.sum_eq_of_intrinsicInterior
    (f : ι → E → EReal) (x : E)
    (h_ne_bot : ∀ i, ∀ y : E, f i y ≠ ⊥)
    (hconvex : ∀ i, is_convex_function (f i))
    (hqual : (⋂ i, intrinsicInterior ℝ (effective_domain (f i))).Nonempty) :
    ∂ (fun y ↦ ∑ i, f i y)(x) = ∑ i, ∂ (f i)(x) := by
  classical
  have hqual_univ : (⋂ i ∈ Finset.univ, intrinsicInterior ℝ (effective_domain (f i))).Nonempty := by
    rcases hqual with ⟨x₀, hx₀⟩
    refine ⟨x₀, ?_⟩
    simpa [Set.mem_iInter] using hx₀
  simpa using
    Subdifferential.finset_sum_eq_of_intrinsicInterior
      f x Finset.univ (fun i _ y ↦ h_ne_bot i y) (fun i _ ↦ hconvex i) hqual_univ

/-- For a finite family of convex functions that avoid bottom and share an intrinsic-interior
effective-domain point, the continuous-dual subdifferential of their sum is the sum of their
continuous-dual subdifferentials. -/
theorem StrongDualSubdifferential.sum_eq_of_intrinsicInterior
    (f : ι → E → EReal) (x : E)
    (h_ne_bot : ∀ i, ∀ y : E, f i y ≠ ⊥)
    (hconvex : ∀ i, is_convex_function (f i))
    (hqual : (⋂ i, intrinsicInterior ℝ (effective_domain (f i))).Nonempty) :
    ∂ₛ (fun y ↦ ∑ i, f i y)(x) = ∑ i, ∂ₛ (f i)(x) := by
  let e : (Module.Dual ℝ E) ≃ₗ[ℝ] StrongDual ℝ E := LinearMap.toContinuousLinearMap
  have hsub :
      ∂ (fun y ↦ ∑ i, f i y)(x) = ∑ i, ∂ (f i)(x) :=
    Subdifferential.sum_eq_of_intrinsicInterior
      f x h_ne_bot hconvex hqual
  have himage :
      e '' ∂ (fun y ↦ ∑ i, f i y)(x) = ∑ i, e '' ∂ (f i)(x) := by
    rw [hsub]
    simpa using Set.image_finsetSum e Finset.univ (fun i ↦ ∂ (f i)(x))
  have hstrong : ∀ i, e '' ∂ (f i)(x) = ∂ₛ (f i)(x) := by
    intro i
    simpa [e] using (strongDualSubdifferential_eq_image_subdifferential (f i) x).symm
  calc
    strongDualSubdifferential (fun y ↦ ∑ i, f i y) x =
        e '' subdifferential (fun y ↦ ∑ i, f i y) x :=
      strongDualSubdifferential_eq_image_subdifferential _ _
    _ = ∑ i, e '' ∂ (f i)(x) := himage
    _ = ∑ i, ∂ₛ (f i)(x) := by
      simp_rw [hstrong]

end

/-- For a finite family of real-valued functions convex on a finite-dimensional real normed
space, the continuous-dual subdifferential of their pointwise sum at any point is the finite
Minkowski sum of their individual continuous-dual subdifferentials at that point. -/
theorem subdifferentialAt_finset_sum_eq_sum_subdifferentialAt
    {m : ℕ} (f : Fin m → E → ℝ) (x : E)
    (hconvex : ∀ i : Fin m, ConvexOn ℝ Set.univ (f i)) :
    subdifferentialAt (fun y ↦ ∑ i : Fin m, f i y) x =
      ∑ i : Fin m, subdifferentialAt (f i) x := by
  let F : Fin m → E → EReal := fun i y ↦ (f i y : EReal)
  have h_ne_bot : ∀ i : Fin m, ∀ y : E, F i y ≠ ⊥ := by
    intro i y
    simp [F]
  have hconvexF : ∀ i : Fin m, is_convex_function (F i) := by
    intro i
    refine (is_convex_function_iff_convexOn_toReal ?_).2 ?_
    · intro y hy
      simp [F]
    · simpa [F, effective_domain] using hconvex i
  have hqual : (⋂ i : Fin m, intrinsicInterior ℝ (effective_domain (F i))).Nonempty := by
    refine ⟨x, ?_⟩
    simp [F, effective_domain]
  have hsum :
      (fun y ↦ ((∑ i : Fin m, f i y : ℝ) : EReal)) = fun y ↦ ∑ i : Fin m, F i y := by
    funext y
    change Real.toEReal (∑ i : Fin m, f i y) =
      ∑ i : Fin m, Real.toEReal (f i y)
    exact
      map_sum (⟨⟨Real.toEReal, EReal.coe_zero⟩, EReal.coe_add⟩ : ℝ →+ EReal)
        (fun i : Fin m ↦ f i y) Finset.univ
  unfold subdifferentialAt
  rw [hsum]
  simpa [F] using
    StrongDualSubdifferential.sum_eq_of_intrinsicInterior
      F x h_ne_bot hconvexF hqual
