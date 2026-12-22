/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.SplitClosure

import Mathlib.Analysis.Convex.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import ReasLib.Optimization.IntegerProgramming.IntegerHyperplane
import ReasLib.Optimization.IntegerProgramming.IntegralPolyhedron

/-!
# Integer points and rounding in split halfspaces

For a split normal supported on the integer coordinates, relatively prime
coefficients guarantee an integer point on every integer level of its linear
form. The convex hull of the mixed-integer points satisfying `π · x ≤ δ`
is the real halfspace `π · x ≤ ⌊δ⌋`.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 5.2.
-/

public section

open scoped BigOperators IntegerVectorNotation Matrix

variable {n : ℕ}

/-- If `c = t • π` at the integer level, then `Int.realDotProduct c`
is the real scalar multiple `(t : ℝ) * Int.realDotProduct π`. -/
private lemma Split.dot_eq_intMul_of_coeff_eq
    (π c : Fin n → ℤ)
    (t : ℤ)
    (hc : c = fun j ↦ t * π j)
    (x : Fin n → ℝ) :
    Int.realDotProduct c x = (t : ℝ) * Int.realDotProduct π x := by
  have hcast : (fun j ↦ (c j : ℝ)) = (t : ℝ) • (fun j ↦ (π j : ℝ)) := by
    funext j
    simp [hc, Int.cast_mul, Pi.smul_apply, smul_eq_mul]
  simp only [Int.realDotProduct, hcast, smul_dotProduct, smul_eq_mul]

/-- Primitive split coefficients admit an integer Bézout
combination equal to `1`. -/
lemma Split.exists_bezout_coefficients
    (I : Finset (Fin n))
    (s : Split I)
    (hprimitive : s.IsPrimitive) :
    ∃ u : Fin n → ℤ, ∑ j : Fin n, s.π j * u j = 1 := by
  obtain ⟨v, hv⟩ := Finset.gcd_eq_sum_mul Finset.univ s.π
  have hgcd_unit :
      IsUnit (Finset.univ.gcd fun j : Fin n ↦ s.π j) := by
    apply Int.isUnit_iff_natAbs_eq.mpr
    apply Nat.dvd_one.mp
    rw [← hprimitive]
    exact Finset.dvd_gcd fun j hj ↦
      Int.natAbs_dvd_natAbs.mpr (Finset.gcd_dvd hj)
  rcases hgcd_unit with ⟨u, hu⟩
  refine ⟨fun j ↦ (↑(u⁻¹) : ℤ) * v j, ?_⟩
  have hv' : (Finset.univ.gcd fun j : Fin n ↦ s.π j : ℤ) = ∑ j : Fin n, s.π j * v j := by
    simpa using hv
  calc
    ∑ j : Fin n, s.π j * ((↑(u⁻¹) : ℤ) * v j)
        = (↑(u⁻¹) : ℤ) * ∑ j : Fin n, s.π j * v j := by
            calc
              ∑ j : Fin n, s.π j * ((↑(u⁻¹) : ℤ) * v j)
                  = ∑ j : Fin n, (↑(u⁻¹) : ℤ) * (s.π j * v j) := by
                      refine Finset.sum_congr rfl ?_
                      intro j hj
                      ring
              _ = (↑(u⁻¹) : ℤ) * ∑ j : Fin n, s.π j * v j := by
                    rw [Finset.mul_sum]
    _ = (↑(u⁻¹) : ℤ) * (Finset.univ.gcd fun j : Fin n ↦ s.π j) := by rw [hv']
    _ = 1 := by
          rw [← hu]
          simp

/-- If the split coefficients are primitive, then every
integral right-hand side occurs on a lattice point of the split hyperplane. -/
lemma Split.exists_int_on_level
    (I : Finset (Fin n))
    (s : Split I)
    (hprimitive : s.IsPrimitive)
    (rhs : ℤ) :
    ∃ x : Fin n → ℤ, ∑ j : Fin n, s.π j * x j = rhs :=
  integer_points_on_hyperplane_of_bezout s.π
    (Split.exists_bezout_coefficients I s hprimitive) rhs

/-- If the split coefficients are relatively prime on the integer-variable indices,
the equation `π x = π₀` admits an integer solution. -/
theorem Split.exists_int_on_hyperplane
    (I : Finset (Fin n))
    (s : Split I)
    (hprimitive : s.IsPrimitive) :
    ∃ x : Fin n → ℤ, ∑ j : Fin n, s.π j * x j = s.π0 :=
  Split.exists_int_on_level I s hprimitive s.π0

/-- A point integral on `I` that satisfies the split halfspace at `δ` also satisfies
it at `⌊δ⌋`, since the split value is an integer. -/
lemma Split.dot_le_floor_of_integral_coordinates
    (I : Finset (Fin n))
    (s : Split I)
    (δ : ℝ)
    {x : Fin n → ℝ}
    (hx_int : ∀ j ∈ I, ∃ z : ℤ, x j = (z : ℝ))
    (hxδ : Int.realDotProduct s.π x ≤ δ) :
    Int.realDotProduct s.π x ≤ (Int.floor δ : ℝ) := by
  obtain ⟨z, hz⟩ := split_dot_integral_of_integral_coordinates I s hx_int
  have hz_real : (z : ℝ) ≤ δ := by
    simpa [hz] using hxδ
  have hz_int : z ≤ Int.floor δ := (Int.le_floor).2 hz_real
  -- After identifying the split value with an integer, the floor bound is immediate.
  have hz_floor_real : (z : ℝ) ≤ (Int.floor δ : ℝ) := by
    exact_mod_cast hz_int
  simpa [hz] using hz_floor_real

/-- For any fixed continuous coordinates, the rounded boundary hyperplane of a
primitive split contains a point integral on `I` with those coordinates unchanged. -/
lemma Split.exists_mixed_integer_point_on_floor_hyperplane
    (I : Finset (Fin n))
    (s : Split I)
    (δ : ℝ)
    (hprimitive : s.IsPrimitive)
    (x : Fin n → ℝ) :
    ∃ y : Fin n → ℝ,
      (∀ j ∈ I, ∃ z : ℤ, y j = (z : ℝ)) ∧
      (∀ j ∈ Iᶜ, y j = x j) ∧
      Int.realDotProduct s.π y = (Int.floor δ : ℝ) := by
  obtain ⟨z, hz⟩ :=
    Split.exists_int_on_level I s hprimitive (Int.floor δ)
  let y : Fin n → ℝ := fun j ↦ if hj : j ∈ I then (z j : ℝ) else x j
  refine ⟨y, ?_, ?_, ?_⟩
  · intro j hj
    refine ⟨z j, ?_⟩
    simp [y, hj]
  · intro j hj
    simp [y, show ¬ j ∈ I by simpa using hj]
  · have hz_real : ∑ j : Fin n, (s.π j : ℝ) * (z j : ℝ) = (Int.floor δ : ℝ) := by
      exact_mod_cast hz
    -- The split ignores the continuous coordinates because its coefficients vanish there.
    calc
      Int.realDotProduct s.π y = ∑ j : Fin n, (s.π j : ℝ) * y j := by
        rw [Int.realDotProduct_eq_sum]
      _ = ∑ j : Fin n, (s.π j : ℝ) * (z j : ℝ) := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        by_cases hjI : j ∈ I
        · simp [y, hjI]
        · have hzero : s.π j = 0 := by
            exact s.coeff_eq_zero_of_not_mem hjI
          simp [y, hjI, hzero]
      _ = (Int.floor δ : ℝ) := hz_real

/-- If an integral objective has an attained maximum on the
rounded split halfspace, then its coefficients are a nonnegative integer multiple of `s.π`. -/
lemma Split.exists_nonneg_int_objective_multiple
    (I : Finset (Fin n))
    (s : Split I)
    (δ : ℝ)
    (hprimitive : s.IsPrimitive)
    (c : Fin n → ℤ)
    (z : ℝ)
    (hz : IsGreatest
      (((Int.cast ∘ c) ⬝ᵥ ·) '' {x : Fin n → ℝ | Int.realDotProduct s.π x ≤ (Int.floor δ : ℝ)}) z) :
    ∃ t : ℤ, 0 ≤ t ∧ c = fun j ↦ t * s.π j := by
  obtain ⟨y, hy_int, hy_cont, hy_eq⟩ :=
    Split.exists_mixed_integer_point_on_floor_hyperplane I s δ hprimitive (fun _ ↦ 0)
  have hy_mem : y ∈ {x : Fin n → ℝ | Int.realDotProduct s.π x ≤ (Int.floor δ : ℝ)} := by
    simp [hy_eq]
  have hkernel :
      ∀ i j : Fin n, c i * s.π j = c j * s.π i := by
    intro i j
    let d : Fin n → ℝ :=
      Pi.single i (s.π j : ℝ) - Pi.single j (s.π i : ℝ)
    have hd_split : Int.realDotProduct s.π d = 0 := by
      -- The chosen direction lies in the kernel of the defining split functional.
      rw [show d = Pi.single i (s.π j : ℝ) + (-1 : ℝ) • Pi.single j (s.π i : ℝ) by
        ext k
        simp [d, sub_eq_add_neg]]
      rw [Int.realDotProduct_add_smul]
      simp only [Int.realDotProduct, dotProduct_single]
      ring
    have hshift_mem :
        ∀ a : ℝ, y + a • d ∈ {x : Fin n → ℝ | Int.realDotProduct s.π x ≤ (Int.floor δ : ℝ)} := by
      intro a
      -- Kernel directions preserve the rounded halfspace.
      change Int.realDotProduct s.π (y + a • d) ≤ (Int.floor δ : ℝ)
      calc
        Int.realDotProduct s.π (y + a • d) = Int.realDotProduct s.π y + a * Int.realDotProduct s.π d := by
          simpa using Int.realDotProduct_add_smul s.π y d a
        _ = Int.realDotProduct s.π y := by rw [hd_split]; ring
        _ = (Int.floor δ : ℝ) := hy_eq
        _ ≤ (Int.floor δ : ℝ) := le_rfl
    have hbound :
        ∀ a : ℝ, Int.realDotProduct c (y + a • d) ≤ z := by
      intro a
      exact hz.2 ⟨y + a • d, hshift_mem a, rfl⟩
    let v : ℝ := Int.realDotProduct c y
    let m : ℝ := Int.realDotProduct c d
    have h1 : v + m ≤ z := by
      have h1raw : Int.realDotProduct c (y + (1 : ℝ) • d) ≤ z := hbound 1
      calc
        v + m = Int.realDotProduct c (y + (1 : ℝ) • d) := by
          dsimp [v, m]
          rw [Int.realDotProduct_add_smul]
          ring
        _ ≤ z := h1raw
    have h2 : v + (2 : ℝ) * m ≤ z := by
      have h2raw : Int.realDotProduct c (y + (2 : ℝ) • d) ≤ z := hbound 2
      calc
        v + (2 : ℝ) * m = Int.realDotProduct c (y + (2 : ℝ) • d) := by
          dsimp [v, m]
          rw [Int.realDotProduct_add_smul]
        _ ≤ z := h2raw
    have hneg1 : v + (-1 : ℝ) * m ≤ z := by
      have hneg1raw : Int.realDotProduct c (y + (-1 : ℝ) • d) ≤ z := hbound (-1)
      calc
        v + (-1 : ℝ) * m = Int.realDotProduct c (y + (-1 : ℝ) • d) := by
          dsimp [v, m]
          rw [Int.realDotProduct_add_smul]
        _ ≤ z := hneg1raw
    have hneg2 : v + (-2 : ℝ) * m ≤ z := by
      have hneg2raw : Int.realDotProduct c (y + (-2 : ℝ) • d) ≤ z := hbound (-2)
      calc
        v + (-2 : ℝ) * m = Int.realDotProduct c (y + (-2 : ℝ) • d) := by
          dsimp [v, m]
          rw [Int.realDotProduct_add_smul]
        _ ≤ z := hneg2raw
    have hm_nonpos : m ≤ 0 := by
      by_contra hm_pos
      have hm_pos' : 0 < m := lt_of_not_ge hm_pos
      obtain ⟨N, hN⟩ := exists_nat_gt ((z - v) / m)
      have hN' : z - v < (N : ℝ) * m := by
        exact (div_lt_iff₀ hm_pos').mp hN
      have hNbound : Int.realDotProduct c (y + (N : ℝ) • d) ≤ z := hbound N
      have hNlarge : z < Int.realDotProduct c (y + (N : ℝ) • d) := by
        calc
          z < v + (N : ℝ) * m := by linarith
          _ = Int.realDotProduct c (y + (N : ℝ) • d) := by
                dsimp [v, m]
                rw [Int.realDotProduct_add_smul]
      exact (not_lt_of_ge hNbound hNlarge).elim
    have hm_nonneg : 0 ≤ m := by
      by_contra hm_neg
      have hm_neg' : m < 0 := lt_of_not_ge hm_neg
      have hminus_pos : 0 < -m := by linarith
      obtain ⟨N, hN⟩ := exists_nat_gt ((z - v) / (-m))
      have hN' : z - v < (N : ℝ) * (-m) := by
        exact (div_lt_iff₀ hminus_pos).mp hN
      have hNbound : Int.realDotProduct c (y + (-(N : ℝ)) • d) ≤ z := hbound (-(N : ℝ))
      have hNlarge : z < Int.realDotProduct c (y + (-(N : ℝ)) • d) := by
        calc
          z < v + (N : ℝ) * (-m) := by linarith
          _ = Int.realDotProduct c (y + (-(N : ℝ)) • d) := by
                dsimp [v, m]
                rw [Int.realDotProduct_add_smul]
                ring
      exact (not_lt_of_ge hNbound hNlarge).elim
    have hm : m = 0 := by
      linarith
    have hm_eval : m = ((c i * s.π j - c j * s.π i : ℤ) : ℝ) := by
      -- Evaluating the objective on `d` produces the 2x2 determinant relation.
      dsimp [m]
      rw [show d = Pi.single i (s.π j : ℝ) + (-1 : ℝ) • Pi.single j (s.π i : ℝ) by
        ext k
        simp [d, sub_eq_add_neg]]
      rw [Int.realDotProduct_add_smul]
      simp only [Int.realDotProduct, dotProduct_single]
      norm_num
      ring
    have hint_zero : c i * s.π j - c j * s.π i = 0 := by
      have hreal : ((c i * s.π j - c j * s.π i : ℤ) : ℝ) = 0 := by
        simpa [m, hm_eval] using hm
      exact_mod_cast hreal
    exact sub_eq_zero.mp hint_zero
  obtain ⟨u, hu⟩ := Split.exists_bezout_coefficients I s hprimitive
  let t : ℤ := ∑ j : Fin n, c j * u j
  have hc : c = fun j ↦ t * s.π j := by
    funext i
    -- Bézout coefficients reconstruct the whole objective from its value on the primitive row.
    calc
      c i = c i * 1 := by ring
      _ = c i * ∑ j : Fin n, s.π j * u j := by rw [hu]
      _ = ∑ j : Fin n, c i * (s.π j * u j) := by rw [Finset.mul_sum]
      _ = ∑ j : Fin n, (c j * s.π i) * u j := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            calc
              c i * (s.π j * u j) = (c i * s.π j) * u j := by ring
              _ = (c j * s.π i) * u j := by rw [hkernel i j]
      _ = s.π i * ∑ j : Fin n, c j * u j := by
            calc
              ∑ j : Fin n, (c j * s.π i) * u j
                  = ∑ j : Fin n, s.π i * (c j * u j) := by
                      refine Finset.sum_congr rfl ?_
                      intro j hj
                      ring
              _ = s.π i * ∑ j : Fin n, c j * u j := by
                    rw [Finset.mul_sum]
      _ = t * s.π i := by
            ring
  obtain ⟨xmax, hxmax_mem, hxmax_eq⟩ := hz.1
  obtain ⟨wz, hwz⟩ := Split.exists_int_on_level I s hprimitive 1
  let w : Fin n → ℝ := Int.cast ∘ wz
  have hw_split : Int.realDotProduct s.π w = 1 := by
    have hw_split_sum : ∑ j : Fin n, (s.π j : ℝ) * (wz j : ℝ) = 1 := by
      exact_mod_cast hwz
    simpa [w, Int.realDotProduct_eq_sum] using hw_split_sum
  have hw_obj : Int.realDotProduct c w = (t : ℝ) := by
    -- The proportionality description reduces the objective on `w` to the split value `1`.
    simpa [hw_split] using Split.dot_eq_intMul_of_coeff_eq s.π c t hc w
  have ht_nonneg : 0 ≤ t := by
    by_contra ht_neg
    have hxmax_le : Int.realDotProduct s.π xmax ≤ (Int.floor δ : ℝ) := hxmax_mem
    have hxshift_mem : xmax - w ∈ {x : Fin n → ℝ | Int.realDotProduct s.π x ≤ (Int.floor δ : ℝ)} := by
      -- Moving one unit in the negative split direction preserves feasibility.
      change Int.realDotProduct s.π (xmax - w) ≤ (Int.floor δ : ℝ)
      calc
        Int.realDotProduct s.π (xmax - w) = Int.realDotProduct s.π xmax + (-1 : ℝ) * Int.realDotProduct s.π w := by
          simpa [sub_eq_add_neg] using
            (show Int.realDotProduct s.π (xmax + (-1 : ℝ) • w) =
                Int.realDotProduct s.π xmax + (-1 : ℝ) * Int.realDotProduct s.π w by
              rw [Int.realDotProduct_add_smul])
        _ = Int.realDotProduct s.π xmax - 1 := by rw [hw_split]; ring
        _ ≤ (Int.floor δ : ℝ) := by linarith [hxmax_le]
    have hxshift_val : Int.realDotProduct c (xmax - w) = z - (t : ℝ) := by
      -- The shifted point improves the objective by `-t`.
      have hxmax_split : Int.realDotProduct c xmax = z := by
        exact hxmax_eq
      calc
        Int.realDotProduct c (xmax - w) = Int.realDotProduct c xmax + (-1 : ℝ) * Int.realDotProduct c w := by
          simpa [sub_eq_add_neg] using
            (show Int.realDotProduct c (xmax + (-1 : ℝ) • w) =
                Int.realDotProduct c xmax + (-1 : ℝ) * Int.realDotProduct c w by
              rw [Int.realDotProduct_add_smul])
        _ = z - (t : ℝ) := by rw [hxmax_split, hw_obj]; ring
    have hcontra : z < Int.realDotProduct c (xmax - w) := by
      rw [hxshift_val]
      have ht_neg_real : (t : ℝ) < 0 := by
        exact_mod_cast (lt_of_not_ge ht_neg : t < 0)
      linarith
    exact (not_lt_of_ge (hz.2 ⟨xmax - w, hxshift_mem, rfl⟩) hcontra).elim
  exact ⟨t, ht_nonneg, hc⟩

/-- Every finite maximum of an integral objective on the
rounded split halfspace is an integer. -/
private lemma Split.int_maximum_on_floor_halfspace
    (I : Finset (Fin n))
    (s : Split I)
    (δ : ℝ)
    (hprimitive : s.IsPrimitive)
    (c : Fin n → ℤ)
    (z : ℝ)
    (hz : IsGreatest
      (((Int.cast ∘ c) ⬝ᵥ ·) '' {x : Fin n → ℝ | Int.realDotProduct s.π x ≤ (Int.floor δ : ℝ)}) z) :
    ∃ k : ℤ, z = k := by
  obtain ⟨t, ht_nonneg, hc⟩ :=
    Split.exists_nonneg_int_objective_multiple I s δ hprimitive c z hz
  obtain ⟨wz, hwz⟩ :=
    Split.exists_int_on_level I s hprimitive (Int.floor δ)
  let w : Fin n → ℝ := Int.cast ∘ wz
  have hw_split : Int.realDotProduct s.π w = (Int.floor δ : ℝ) := by
    have hw_split_sum : ∑ j : Fin n, (s.π j : ℝ) * (wz j : ℝ) = (Int.floor δ : ℝ) := by
      exact_mod_cast hwz
    simpa [w, Int.realDotProduct_eq_sum] using hw_split_sum
  have hw_mem : w ∈ {x : Fin n → ℝ | Int.realDotProduct s.π x ≤ (Int.floor δ : ℝ)} := by
    simp [hw_split]
  have hw_obj : Int.realDotProduct c w = ((t * Int.floor δ : ℤ) : ℝ) := by
    -- On the rounded boundary, the proportional objective evaluates to the corresponding integer.
    calc
      Int.realDotProduct c w = (t : ℝ) * Int.realDotProduct s.π w := by
        simpa using Split.dot_eq_intMul_of_coeff_eq s.π c t hc w
      _ = (t : ℝ) * (Int.floor δ : ℝ) := by rw [hw_split]
      _ = ((t * Int.floor δ : ℤ) : ℝ) := by exact_mod_cast rfl
  obtain ⟨xmax, hxmax_mem, hxmax_eq⟩ := hz.1
  have hxmax_split : Int.realDotProduct c xmax = z := by
    exact hxmax_eq
  have hz_le : z ≤ ((t * Int.floor δ : ℤ) : ℝ) := by
    -- Nonnegative proportional objectives are maximized on the boundary `Int.realDotProduct s.π x = ⌊δ⌋`.
    calc
      z = Int.realDotProduct c xmax := hxmax_split.symm
      _ = (t : ℝ) * Int.realDotProduct s.π xmax := by
            simpa using Split.dot_eq_intMul_of_coeff_eq s.π c t hc xmax
      _ ≤ (t : ℝ) * (Int.floor δ : ℝ) := by
            have ht_nonneg_real : 0 ≤ (t : ℝ) := by exact_mod_cast ht_nonneg
            exact mul_le_mul_of_nonneg_left hxmax_mem ht_nonneg_real
      _ = ((t * Int.floor δ : ℤ) : ℝ) := by exact_mod_cast rfl
  have hz_ge : ((t * Int.floor δ : ℤ) : ℝ) ≤ z := by
    -- The boundary lattice point attains that upper bound.
    have hw_bound : Int.realDotProduct c w ≤ z := hz.2 ⟨w, hw_mem, rfl⟩
    simpa [hw_obj] using hw_bound
  refine ⟨t * Int.floor δ, ?_⟩
  exact le_antisymm hz_le hz_ge

/-- The rounded split halfspace is a rational polyhedron. -/
private lemma Split.floor_halfspace_is_rational_polyhedron
    (I : Finset (Fin n))
    (s : Split I)
    (δ : ℝ) :
    is_rational_polyhedron {x : Fin n → ℝ | Int.realDotProduct s.π x ≤ (Int.floor δ : ℝ)} := by
  let A : Matrix (Fin 1) (Fin n) ℚ := Matrix.of fun _ j ↦ s.π j
  let b : Fin 1 → ℚ := fun _ ↦ Int.floor δ
  refine is_rational_polyhedron_iff.mpr ⟨1, A, b, ?_⟩
  ext x
  constructor
  · intro hx
    apply (mem_rational_matrix_polyhedron A b x).mpr
    intro i
    fin_cases i
    simpa [A, b, Int.realDotProduct_eq_sum, Matrix.mulVec, Matrix.map_apply, dotProduct]
      using hx
  · intro hx
    change Int.realDotProduct s.π x ≤ (Int.floor δ : ℝ)
    have hx0 := ((mem_rational_matrix_polyhedron A b x).mp hx) 0
    simpa [A, b, Int.realDotProduct_eq_sum, Matrix.mulVec, Matrix.map_apply, dotProduct]
      using hx0

/-- Every integer point of the rounded split halfspace is a
mixed-integer point of the original split halfspace. -/
private lemma Split.integer_points_floor_halfspace_subset
    (I : Finset (Fin n))
    (s : Split I)
    (δ : ℝ) :
    ({x : Fin n → ℝ | Int.realDotProduct s.π x ≤ (Int.floor δ : ℝ)} ∩ ℤ^n) ⊆
      {x : Fin n → ℝ |
        (∀ j ∈ I, ∃ z : ℤ, x j = (z : ℝ)) ∧ Int.realDotProduct s.π x ≤ δ} := by
  intro x hx
  rcases (mem_integerVectors_iff_forall).mp hx.2 with hx_int
  refine ⟨?_, le_trans hx.1 (Int.floor_le δ)⟩
  intro j hj
  rcases hx_int j with ⟨z, hz⟩
  exact ⟨z, hz.symm⟩

/-- If the coefficients of the split vector are relatively prime on
the integer-variable indices, then the mixed-integer halfspace
`{x ∈ ℤ^I × ℝ^C | π x ≤ δ}` has convex hull equal to the rounded real halfspace
`{x ∈ ℝ^n | π x ≤ ⌊δ⌋}`. -/
theorem Split.convexHull_eq_floor_halfspace
    (I : Finset (Fin n))
    (s : Split I)
    (δ : ℝ)
    (hprimitive : s.IsPrimitive) :
    convexHull ℝ
      {x : Fin n → ℝ |
        (∀ j ∈ I, ∃ z : ℤ, x j = (z : ℝ)) ∧ Int.realDotProduct s.π x ≤ δ} =
      {x : Fin n → ℝ | Int.realDotProduct s.π x ≤ (Int.floor δ : ℝ)} := by
  apply Set.Subset.antisymm
  · -- Every generator satisfies the rounded inequality, and convexity preserves that inclusion.
    refine convexHull_min ?_
      (by
        simpa only [Int.realDotProduct, dotProductBilin_apply_apply] using
          convex_halfSpace_le
            (dotProductBilin ℝ ℝ (fun j ↦ (s.π j : ℝ))).isLinear (Int.floor δ : ℝ))
    intro x hx
    exact Split.dot_le_floor_of_integral_coordinates I s δ hx.1 hx.2
  · intro x hx
    let roundedHalfspace : Set (Fin n → ℝ) :=
      {y : Fin n → ℝ | Int.realDotProduct s.π y ≤ (Int.floor δ : ℝ)}
    let mixedHalfspace : Set (Fin n → ℝ) :=
      {y : Fin n → ℝ |
        (∀ j ∈ I, ∃ z : ℤ, y j = (z : ℝ)) ∧ Int.realDotProduct s.π y ≤ δ}
    have hrounded_rational :
        is_rational_polyhedron roundedHalfspace :=
      Split.floor_halfspace_is_rational_polyhedron I s δ
    have hrounded_integral : ReasLib.Optimization.IntegerProgramming.is_integral roundedHalfspace := by
      -- Every attained maximum of an integral objective on this rational halfspace is integral.
      refine
        (rational_polyhedron_is_integral_iff_integral_linear_maxima_are_integer
          roundedHalfspace hrounded_rational).2 ?_
      intro c z hz
      exact Split.int_maximum_on_floor_halfspace I s δ hprimitive c z hz
    have hrounded_eq_hull :
        roundedHalfspace = convexHull ℝ (roundedHalfspace ∩ ℤ^n) := by
      have hLattice : integerVectors n = Set.range (fun z : Fin n → ℤ ↦ Int.cast ∘ z) := by
        ext y
        rw [mem_integerVectors_iff]
        exact exists_congr fun z => eq_comm
      rw [hLattice]
      exact ReasLib.Optimization.IntegerProgramming.is_integral_iff.mp hrounded_integral
    have hinteger_subset : roundedHalfspace ∩ ℤ^n ⊆ mixedHalfspace := by
      exact Split.integer_points_floor_halfspace_subset I s δ
    -- Rewrite the rounded halfspace as the hull of its integer points, then enlarge generators to
    -- the mixed-integer halfspace by monotonicity.
    have hx_hull : x ∈ convexHull ℝ (roundedHalfspace ∩ ℤ^n) := by
      rw [← hrounded_eq_hull]
      exact hx
    exact (convexHull_mono hinteger_subset) hx_hull
