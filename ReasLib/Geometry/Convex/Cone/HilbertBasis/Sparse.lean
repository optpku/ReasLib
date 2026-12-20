/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Geometry.Convex.Cone.HilbertBasis
public import ReasLib.Geometry.Convex.Cone.Coefficients
import ReasLib.Geometry.Convex.Cone.Rational
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sparse integral combinations from Hilbert bases

If a finite integral Hilbert basis generates a salient real cone in `ℝⁿ`, every
integral point of the cone is a nonnegative integer combination supported on at
most `2 * n - 1` generator indices.

For a nonzero point, the proof maximizes the sum of the nonnegative real
coefficients on the nonzero generators, then minimizes the support among
maximizers. The resulting support is linearly independent. Taking the integer
parts of the coefficients leaves an integral remainder, which the Hilbert
basis property represents using nonnegative integer coefficients. Maximality
of the original coefficient sum bounds the support required for the remainder.
-/

public section

open scoped BigOperators

namespace PointedCone

variable {n k : ℕ}

/-- Equality of integral vectors follows from equality of their rational
casts, including a finitely supported integral combination. -/
private lemma int_eq_of_rat_finsupp_sum_eq
    {ι : Type*} [Finite ι]
    (a : ι → Fin n → ℤ)
    {z : Fin n → ℤ}
    {μ : ι →₀ ℕ}
    (hz :
      (fun t ↦ (z t : ℚ)) =
        μ.sum (fun i m ↦ m • fun t ↦ (a i t : ℚ))) :
    z = μ.sum (fun i m ↦ m • a i) := by
  ext t
  have hcast :
      ((μ.sum (fun i m ↦ m • a i)) t : ℚ) =
        (μ.sum (fun i m ↦ m • fun s ↦ (a i s : ℚ))) t := by
    simp [Finsupp.sum, Finset.sum_apply]
  have hcoord : (z t : ℚ) = ((μ.sum (fun i m ↦ m • a i)) t : ℚ) :=
    (congrFun hz t).trans hcast.symm
  exact_mod_cast hcoord

/-- Flooring a nonnegative real coefficient representation leaves an
integral remainder represented by the fractional parts. -/
private lemma exists_floor_remainder
    {ι : Type*} [Fintype ι]
    (a : ι → Fin n → ℤ)
    (x : Fin n → ℤ)
    (c : ι → ℝ)
    (hc_nonneg : ∀ i, 0 ≤ c i)
    (hc_eq :
      (fun t ↦ (x t : ℝ)) = ∑ i, c i • (fun t ↦ (a i t : ℝ))) :
    ∃ μ₀ : ι →₀ ℕ, ∃ ρ : Fin n → ℤ,
      x = μ₀.sum (fun i m ↦ m • a i) + ρ ∧
        (fun t ↦ (ρ t : ℝ)) =
          ∑ i, Int.fract (c i) • (fun t ↦ (a i t : ℝ)) ∧
        ∀ i, ((μ₀ i : ℕ) : ℝ) = (Int.floor (c i) : ℝ) := by
  classical
  let μNat : ι → ℕ := fun i ↦ Int.toNat (Int.floor (c i))
  let μ₀ : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm μNat
  have hμ_cast : ∀ i : ι, ((μ₀ i : ℕ) : ℝ) = (Int.floor (c i) : ℝ) := by
    intro i
    have hfloor_nonneg : 0 ≤ Int.floor (c i) := Int.floor_nonneg.mpr (hc_nonneg i)
    calc
      ((μ₀ i : ℕ) : ℝ) = (Int.toNat (Int.floor (c i)) : ℝ) := by
        simp [μ₀, μNat]
      _ = (Int.floor (c i) : ℝ) := by
        exact_mod_cast (Int.toNat_of_nonneg hfloor_nonneg)
  have hμ₀_real :
      (fun t ↦ ((μ₀.sum (fun i m ↦ m • a i)) t : ℝ)) =
        ∑ i, (Int.floor (c i) : ℝ) • (fun t ↦ (a i t : ℝ)) := by
    -- Cast the integral floor combination into the same real coefficient space.
    ext t
    have hzero_sum : ∀ i, (0 : ℕ) • a i = 0 := by
      intro i
      simp
    calc
      ((μ₀.sum (fun i m ↦ m • a i)) t : ℝ) =
          ∑ i, ((μ₀ i : ℕ) : ℝ) * (a i t : ℝ) := by
            rw [Finsupp.sum_fintype _ _ hzero_sum, Finset.sum_apply]
            simp
      _ = ∑ i, (Int.floor (c i) : ℝ) * (a i t : ℝ) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hμ_cast i]
      _ = (∑ i, (Int.floor (c i) : ℝ) • (fun s ↦ (a i s : ℝ))) t := by
        simp [Pi.smul_apply]
  let ρ : Fin n → ℤ := x - μ₀.sum (fun i m ↦ m • a i)
  refine ⟨μ₀, ρ, ?_, ?_, hμ_cast⟩
  · -- The integral remainder is defined by subtracting the floor combination.
    ext t
    simp [ρ, sub_eq_add_neg, add_left_comm]
  · -- Subtract the floor combination and use `floor + fract = coefficient` coordinatewise.
    ext t
    calc
      (ρ t : ℝ) = (x t : ℝ) - ((μ₀.sum (fun i m ↦ m • a i)) t : ℝ) := by
        simp [ρ]
      _ = (∑ i, c i * (a i t : ℝ)) -
          ∑ i, (Int.floor (c i) : ℝ) * (a i t : ℝ) := by
            rw [congrFun hc_eq t, congrFun hμ₀_real t]
            simp [Pi.smul_apply]
      _ = ∑ i, (c i - (Int.floor (c i) : ℝ)) * (a i t : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = ∑ i, Int.fract (c i) * (a i t : ℝ) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hdecomp : c i - (Int.floor (c i) : ℝ) = Int.fract (c i) := by
          linarith [Int.floor_add_fract (c i)]
        rw [hdecomp]
      _ = (∑ i, Int.fract (c i) • (fun s ↦ (a i s : ℝ))) t := by
        simp [Pi.smul_apply]

/-- For a nonzero integral point, a mass-maximizing real representation on nonzero generators
with support at most `n` yields an integral Hilbert-basis combination with support at most
`2 * n - 1`. -/
private lemma exists_sparse_integral_combination_of_maxMass
    (a : Fin k → Fin n → ℤ)
    (h_hilbert : IsIntegralHilbertBasis a)
    {x : Fin n → ℤ}
    (hx_ne : x ≠ 0)
    (c : {i : Fin k // a i ≠ 0} → ℝ)
    (hc :
      c ∈ coefficientFiber
        (fun i : {i : Fin k // a i ≠ 0} ↦ fun t ↦ (a i.1 t : ℝ))
        (fun t ↦ (x t : ℝ)))
    (hc_max :
      ∀ d ∈ coefficientFiber
          (fun i : {i : Fin k // a i ≠ 0} ↦ fun t ↦ (a i.1 t : ℝ))
          (fun t ↦ (x t : ℝ)),
        ∑ i, d i ≤ ∑ i, c i)
    (hc_card : (coefficientSupport c).card ≤ n) :
    ∃ μ : Fin k →₀ ℕ,
      μ.support.card ≤ 2 * n - 1 ∧
        x = μ.sum (fun i m ↦ m • a i) := by
  classical
  let ι := {i : Fin k // a i ≠ 0}
  let e : ι ↪ Fin k := Function.Embedding.subtype _
  let v : ι → Fin n → ℝ := fun i ↦ fun t ↦ (a i.1 t : ℝ)
  obtain ⟨μ₀, ρ, hx_floor, hρ_fract, hμ₀_apply⟩ :=
    exists_floor_remainder
      (fun i : ι ↦ a i.1) x c hc.1 hc.2
  have hρ_mem_sub :
      (fun t ↦ (ρ t : ℝ)) ∈
        (PointedCone.hull ℝ (Set.range v) : Set (Fin n → ℝ)) := by
    -- Fractional parts are nonnegative, so the remainder lies in the selected cone.
    exact PointedCone.mem_hull_range_iff_exists_nonneg_smul_sum.mpr
      ⟨fun i ↦ Int.fract (c i), fun i ↦ Int.fract_nonneg (c i), hρ_fract⟩
  have hρ_mem_ambient :
      (fun t ↦ (ρ t : ℝ)) ∈
        (PointedCone.hull ℝ
          (Set.range fun i : Fin k ↦ fun t ↦ (a i t : ℝ)) : Set (Fin n → ℝ)) := by
    apply (Submodule.span_mono ?_) hρ_mem_sub
    rintro y ⟨i, rfl⟩
    exact ⟨i.1, rfl⟩
  have hρ_mem_rat :
      (fun t ↦ (ρ t : ℚ)) ∈
        (PointedCone.hull ℚ
          (Set.range fun i : Fin k ↦ fun t ↦ (a i t : ℚ)) : Set (Fin n → ℚ)) :=
    PointedCone.int_mem_rat_hull_of_mem_real_hull hρ_mem_ambient
  obtain ⟨ν, hν⟩ := h_hilbert ρ hρ_mem_rat
  let νnz : Fin k →₀ ℕ := ν.filter (fun i ↦ a i ≠ 0)
  have hν_sum_filter :
      ν.sum (fun i m ↦ m • fun t ↦ (a i t : ℚ)) =
        νnz.sum (fun i m ↦ m • fun t ↦ (a i t : ℚ)) := by
    -- Coefficients on zero generators can be discarded without changing the sum.
    ext t
    have hzero_sum : ∀ i, (0 : ℕ) • (fun t ↦ (a i t : ℚ)) = 0 := by
      intro i
      simp
    rw [Finsupp.sum_fintype _ _ hzero_sum, Finsupp.sum_fintype _ _ hzero_sum]
    simp only [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hai : a i = 0
    · simp [νnz, hai]
    · simp [νnz, hai]
  have hρ_nz : ρ = νnz.sum (fun i m ↦ m • a i) := by
    exact int_eq_of_rat_finsupp_sum_eq a (hν.trans hν_sum_filter)
  have hνnz_support : (νnz.support : Set (Fin k)) ⊆ Set.range e := by
    intro i hi
    have hi' : i ∈ ν.support.filter (fun j ↦ a j ≠ 0) := by
      simpa [νnz] using hi
    exact ⟨⟨i, (Finset.mem_filter.mp hi').2⟩, rfl⟩
  let νSub : ι →₀ ℕ := Finsupp.comapDomain e νnz e.injective.injOn
  have hν_embed : νSub.embDomain e = νnz := by
    exact Finsupp.embDomain_comapDomain hνnz_support
  have hρ_sub : ρ = νSub.sum (fun i m ↦ m • a i.1) := by
    calc
      ρ = νnz.sum (fun i m ↦ m • a i) := hρ_nz
      _ = (νSub.embDomain e).sum (fun i m ↦ m • a i) := by rw [hν_embed]
      _ = νSub.sum (fun i m ↦ m • a i.1) := Finsupp.sum_embDomain
  have hx_sub : x = (μ₀ + νSub).sum (fun i m ↦ m • a i.1) := by
    calc
      x = μ₀.sum (fun i m ↦ m • a i.1) + ρ := hx_floor
      _ = μ₀.sum (fun i m ↦ m • a i.1) +
          νSub.sum (fun i m ↦ m • a i.1) := by rw [hρ_sub]
      _ = (μ₀ + νSub).sum (fun i m ↦ m • a i.1) := by
        rw [Finsupp.sum_add_index]
        · simp
        · intro i m₁ m₂
          simp [add_smul]
  let d : ι → ℝ := fun i ↦ (Int.floor (c i) : ℝ) + (νSub i : ℝ)
  have hd_fiber : d ∈ coefficientFiber v (fun t ↦ (x t : ℝ)) := by
    constructor
    · intro i
      have hfloor_nonneg : (0 : ℝ) ≤ (Int.floor (c i) : ℝ) := by
        exact_mod_cast Int.floor_nonneg.mpr (hc.1 i)
      exact add_nonneg hfloor_nonneg (Nat.cast_nonneg _)
    · -- Cast the integral reconstruction to identify the competing real coefficients.
      ext t
      have hzero_sum : ∀ i : ι, (0 : ℕ) • a i.1 = 0 := by
        intro i
        simp
      calc
        (x t : ℝ) =
            (((μ₀ + νSub).sum (fun i m ↦ m • a i.1)) t : ℝ) := by
              rw [← congrFun hx_sub t]
        _ = ∑ i : ι, (((μ₀ + νSub) i : ℕ) : ℝ) * (a i.1 t : ℝ) := by
          rw [Finsupp.sum_fintype _ _ hzero_sum, Finset.sum_apply]
          simp
        _ = ∑ i : ι, d i * (a i.1 t : ℝ) := by
          apply Finset.sum_congr rfl
          intro i hi
          simp [d, hμ₀_apply i]
        _ = (∑ i : ι, d i • v i) t := by
          simp [v, Pi.smul_apply]
  have hmass_max := hc_max d hd_fiber
  have hc_mass :
      ∑ i : ι, c i =
        (∑ i : ι, (Int.floor (c i) : ℝ)) + ∑ i : ι, Int.fract (c i) := by
    calc
      ∑ i : ι, c i =
          ∑ i : ι, ((Int.floor (c i) : ℝ) + Int.fract (c i)) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact (Int.floor_add_fract (c i)).symm
      _ = (∑ i : ι, (Int.floor (c i) : ℝ)) +
          ∑ i : ι, Int.fract (c i) := Finset.sum_add_distrib
  have hd_mass :
      ∑ i : ι, d i =
        (∑ i : ι, (Int.floor (c i) : ℝ)) + ∑ i : ι, (νSub i : ℝ) := by
    simp [d, Finset.sum_add_distrib]
  have hν_mass_le :
      ∑ i : ι, (νSub i : ℝ) ≤ ∑ i : ι, Int.fract (c i) := by
    rw [hd_mass, hc_mass] at hmass_max
    linarith
  have hc_support_nonempty : (coefficientSupport c).Nonempty := by
    by_contra hS
    have hS_empty : coefficientSupport c = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    have hc_zero : c = 0 := by
      funext i
      by_contra hci
      have hi : i ∈ coefficientSupport c := mem_coefficientSupport_iff.mpr hci
      rw [hS_empty] at hi
      simp at hi
    have hx_real_zero : (fun t ↦ (x t : ℝ)) = 0 := by
      rw [hc.2, hc_zero]
      simp
    apply hx_ne
    ext t
    have ht := congrFun hx_real_zero t
    have ht' : (x t : ℝ) = 0 := by simpa using ht
    exact_mod_cast ht'
  have hfract_sum_support :
      ∑ i : ι, Int.fract (c i) =
        ∑ i ∈ coefficientSupport c, Int.fract (c i) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro i hi hiS
    have hci : c i = 0 := not_ne_iff.mp (mt mem_coefficientSupport_iff.mpr hiS)
    simp [hci]
  have hfract_lt :
      ∑ i : ι, Int.fract (c i) < ((coefficientSupport c).card : ℝ) := by
    rw [hfract_sum_support]
    calc
      ∑ i ∈ coefficientSupport c, Int.fract (c i) <
          ∑ i ∈ coefficientSupport c, (1 : ℝ) := by
            exact Finset.sum_lt_sum_of_nonempty hc_support_nonempty
              (fun i hi ↦ Int.fract_lt_one (c i))
      _ = ((coefficientSupport c).card : ℝ) := by simp
  have hν_card_mass :
      ((νSub.support.card : ℕ) : ℝ) ≤ ∑ i : ι, (νSub i : ℝ) := by
    calc
      ((νSub.support.card : ℕ) : ℝ) = ∑ i ∈ νSub.support, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ νSub.support, (νSub i : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
      _ = ∑ i : ι, (νSub i : ℝ) := by
        have hsum_support : ∀ i ∈ Finset.univ, i ∉ νSub.support → (νSub i : ℝ) = 0 := by
          intro i hi hiS
          simp [Finsupp.notMem_support_iff.mp hiS]
        exact Finset.sum_subset (Finset.subset_univ _) hsum_support
  have hν_card_lt_n : νSub.support.card < n := by
    exact_mod_cast
      lt_of_le_of_lt hν_card_mass
        (lt_of_le_of_lt hν_mass_le (lt_of_lt_of_le hfract_lt (Nat.cast_le.mpr hc_card)))
  have hν_card : νSub.support.card ≤ n - 1 := by omega
  have hμ_support_subset : μ₀.support ⊆ coefficientSupport c := by
    intro i hi
    apply mem_coefficientSupport_iff.mpr
    intro hci
    have hcast : ((μ₀ i : ℕ) : ℝ) = 0 := by
      rw [hμ₀_apply i, hci]
      simp
    have hμ₀_zero : μ₀ i = 0 := by exact_mod_cast hcast
    exact (Finsupp.mem_support_iff.mp hi) hμ₀_zero
  have hμ_card : μ₀.support.card ≤ n :=
    le_trans (Finset.card_le_card hμ_support_subset) hc_card
  let μ : Fin k →₀ ℕ := (μ₀ + νSub).embDomain e
  have hμ_card_total : μ.support.card ≤ 2 * n - 1 := by
    have hsub_card :
        (μ₀ + νSub).support.card ≤ μ₀.support.card + νSub.support.card := by
      calc
        (μ₀ + νSub).support.card ≤ (μ₀.support ∪ νSub.support).card :=
          Finset.card_le_card Finsupp.support_add
        _ ≤ μ₀.support.card + νSub.support.card :=
          Finset.card_union_le μ₀.support νSub.support
    have hsub_bound : (μ₀ + νSub).support.card ≤ 2 * n - 1 := by omega
    change ((μ₀ + νSub).support.map e).card ≤ 2 * n - 1
    simpa only [Finset.card_map] using hsub_bound
  refine ⟨μ, hμ_card_total, ?_⟩
  -- Embed the subtype-indexed decomposition back into the original generator family.
  calc
    x = (μ₀ + νSub).sum (fun i m ↦ m • a i.1) := hx_sub
    _ = μ.sum (fun i m ↦ m • a i) := by
      symm
      exact Finsupp.sum_embDomain

/-- If an integral Hilbert-basis family generates a salient real cone, every integral point
in the cone has a nonnegative integral representation supported on at most `2 * n - 1`
generator indices. -/
theorem IsIntegralHilbertBasis.exists_sparse_combination
    (a : Fin k → Fin n → ℤ)
    (h_hilbert : IsIntegralHilbertBasis a)
    (h_pointed :
      ((PointedCone.hull ℝ (Set.range fun i ↦ fun j ↦ (a i j : ℝ)) :
        ConvexCone ℝ (Fin n → ℝ))).Salient)
    {x : Fin n → ℤ}
    (hx :
      (fun i ↦ (x i : ℝ)) ∈
        (PointedCone.hull ℝ (Set.range fun i ↦ fun j ↦ (a i j : ℝ)) :
          Set (Fin n → ℝ))) :
    ∃ μ : Fin k →₀ ℕ,
      μ.support.card ≤ 2 * n - 1 ∧
        x = μ.sum (fun j c ↦ c • a j) := by
  classical
  by_cases hx_zero : x = 0
  · subst x
    refine ⟨0, ?_, ?_⟩
    · simp
    · simp
  · -- Maximize mass over the full coefficient fiber, then minimize support among maximizers.
    let ι := {i : Fin k // a i ≠ 0}
    let v : ι → Fin n → ℝ := fun i ↦ fun t ↦ (a i.1 t : ℝ)
    have hx_sub :
        (fun t ↦ (x t : ℝ)) ∈
          (PointedCone.hull ℝ (Set.range v) : Set (Fin n → ℝ)) := by
      apply (Submodule.span_le.mpr ?_) hx
      rintro y ⟨i, rfl⟩
      by_cases hai : a i = 0
      · have hy_zero : (fun t ↦ (a i t : ℝ)) = (0 : Fin n → ℝ) := by
          ext t
          simp [hai]
        have hzero : (0 : Fin n → ℝ) ∈ PointedCone.hull ℝ (Set.range v) :=
          (PointedCone.hull ℝ (Set.range v)).zero_mem
        change (fun t ↦ (a i t : ℝ)) ∈ PointedCone.hull ℝ (Set.range v)
        rw [hy_zero]
        exact hzero
      · exact Submodule.subset_span ⟨⟨i, hai⟩, rfl⟩
    have hsub_le :
        (PointedCone.hull ℝ (Set.range v) : ConvexCone ℝ (Fin n → ℝ)) ≤
          (PointedCone.hull ℝ
            (Set.range fun i : Fin k ↦ fun t ↦ (a i t : ℝ)) :
              ConvexCone ℝ (Fin n → ℝ)) := by
      apply Submodule.span_mono
      rintro y ⟨i, rfl⟩
      exact ⟨i.1, rfl⟩
    have hsub_pointed :
        ((PointedCone.hull ℝ (Set.range v) : ConvexCone ℝ (Fin n → ℝ))).Salient := by
      intro y hy hy_ne hneg
      exact h_pointed y (hsub_le hy) hy_ne (hsub_le hneg)
    have hv_ne : ∀ i : ι, v i ≠ 0 := by
      intro i hi
      apply i.2
      ext t
      have ht := congrFun hi t
      have ht' : (a i.1 t : ℝ) = 0 := by simpa [v] using ht
      exact_mod_cast ht'
    obtain ⟨c, hc, hc_max, hc_min⟩ :=
      exists_maxMass_minSupport
        v (fun t ↦ (x t : ℝ)) hv_ne hsub_pointed hx_sub
    have hlin : LinearIndependent ℝ (fun i : coefficientSupport c ↦ v i.1) :=
      linearIndependent_support_of_maxMass_minSupport
        v (fun t ↦ (x t : ℝ)) c hc hc_max hc_min
    have hc_card : (coefficientSupport c).card ≤ n := by
      calc
        (coefficientSupport c).card =
            Fintype.card (coefficientSupport c) := by simp
        _ ≤ Module.finrank ℝ (Fin n → ℝ) := hlin.fintype_card_le_finrank
        _ = n := by simp
    exact exists_sparse_integral_combination_of_maxMass
      a h_hilbert hx_zero c hc hc_max hc_card

end PointedCone
