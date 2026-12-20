/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Finset.Piecewise
public import ReasLib.Optimization.IntegerProgramming.CornerPolyhedron
public import ReasLib.Optimization.IntegerProgramming.GomoryMixedInteger
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Tactic.Linarith

/-!
# Gomory mixed-integer cuts for the corner polyhedron

A basic tableau row with fractional right-hand side yields a valid cut for the
corner polyhedron. The first `p` coordinates are treated as integer variables,
and the tableau row is extended by zero outside the nonbasic indices. The cut is
identified with the normalized Gomory mixed-integer halfspace for those data.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Chapter 6.
-/

open scoped BigOperators Matrix

public section

noncomputable section

namespace ReasLib.Optimization.IntegerProgramming

variable {n p : ℕ}

/-- A nonnegative vector that is integral on `I` and satisfies the row equation with right-hand
side `β - z` lies in the Gomory mixed-integer halfspace for `β`, since the integer shift
leaves the positive fractional part unchanged. -/
private lemma gomoryCut_mem_of_shiftedRow
    (I : Finset (Fin n))
    (α : Fin n → ℝ)
    (β : ℝ)
    (x : Fin n → ℝ)
    (hβ : 0 < Int.fract β)
    (z : ℤ)
    (hx_eq : α ⬝ᵥ x = β - (z : ℝ))
    (hx_nonneg : 0 ≤ x)
    (hx_int : ∀ j ∈ I, ∃ k : ℤ, x j = (k : ℝ)) :
    x ∈ gomory_mixed_integer_inequality I α β hβ := by
  have hfract : Int.fract (β - (z : ℝ)) = Int.fract β :=
    Int.fract_sub_intCast β z
  have hβ_shift : 0 < Int.fract (β - (z : ℝ)) := by
    rwa [hfract]
  -- Apply row validity before transporting the coefficient formula across the shift.
  have hx_shift :=
    gomoryMixedIntegerCut_valid_of_row I α (β - (z : ℝ)) x
      hβ_shift hx_eq hx_nonneg hx_int
  rw [mem_gomory_mixed_integer_inequality_iff] at hx_shift ⊢
  simpa only [gomory_mixed_integer_inequality_coefficient_eq, hfract] using hx_shift

/-- A zero row entry has zero coefficient in the Gomory mixed-integer inequality, for both
integer and continuous coordinates. -/
private lemma gomoryCoeff_eq_zero_of_row_eq_zero
    (I : Finset (Fin n))
    (α : Fin n → ℝ)
    (β : ℝ)
    (hβ : 0 < Int.fract β)
    (j : Fin n)
    (hα : α j = 0) :
    gomory_mixed_integer_inequality_coefficient I α β hβ j = 0 := by
  -- Both the integer and continuous coefficient cases vanish at a zero row entry.
  rw [gomory_mixed_integer_inequality_coefficient_eq]
  simp [hα]

/-- The dot product of a zero-extended row with a vector is the sum over the row support. -/
private lemma piecewiseZero_dotProduct_eq_sum
    (s : Finset (Fin n))
    (a x : Fin n → ℝ) :
    (s.piecewise a 0) ⬝ᵥ x = ∑ j ∈ s, a j * x j := by
  -- Split the full finite sum according to membership in the support.
  rw [dotProduct]
  calc
    ∑ j : Fin n, s.piecewise a 0 j * x j =
        ∑ j ∈ s, s.piecewise a 0 j * x j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ s) ?_
      intro j _ hj
      simp only [Finset.piecewise, hj, ↓reduceIte, Pi.zero_apply, zero_mul]
    _ = ∑ j ∈ s, a j * x j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.piecewise, hj, ↓reduceIte]

/-- The normalized Gomory mixed-integer halfspace with positive fractional right-hand side
is convex. -/
private lemma gomoryCut_convex
    (I : Finset (Fin n))
    (α : Fin n → ℝ)
    (β : ℝ)
    (hβ : 0 < Int.fract β) :
    Convex ℝ (gomory_mixed_integer_inequality I α β hβ) := by
  let c : Fin n → ℝ :=
    gomory_mixed_integer_inequality_coefficient I α β hβ
  let f : (Fin n → ℝ) →ₗ[ℝ] ℝ := (dotProductEquiv ℝ (Fin n)) c
  -- Identify the defining coefficient sum with the canonical dot-product linear form.
  simpa only [gomory_mixed_integer_inequality, f, c, dotProductEquiv_apply_apply,
    dotProduct] using
    convex_halfSpace_ge f.isLinear (1 : ℝ)

/-- Zeroing coordinates outside `s` preserves integrality on the first `p` coordinates. -/
private lemma piecewiseZero_integralOnPrefix
    (hp : p ≤ n)
    (s : Finset (Fin n))
    (x : Fin n → ℝ)
    (hx : x ∈ CornerPolyhedron.mixedIntegerPrefixLattice hp)
    (j : Fin n)
    (hj : j.1 < p) :
    ∃ z : ℤ, s.piecewise x 0 j = (z : ℝ) := by
  by_cases hjs : j ∈ s
  · let k : Fin p := ⟨j.1, hj⟩
    obtain ⟨z, hz⟩ := (CornerPolyhedron.memMixedIntegerPrefixLatticeIff hp x).mp hx k
    have hk : Fin.castLE hp k = j := by
      apply Fin.ext
      rfl
    -- On the support, identify `j` with its corresponding prefix coordinate.
    refine ⟨z, ?_⟩
    simpa only [Finset.piecewise, hjs, ↓reduceIte, hk] using hz
  · -- Off the support, the zeroed coordinate is the integer zero.
    refine ⟨0, ?_⟩
    simp only [Finset.piecewise, hjs, ↓reduceIte, Pi.zero_apply, Int.cast_zero]

/-- Zeroing coordinates where the row vanishes preserves membership in its Gomory
mixed-integer halfspace. -/
private lemma mem_gomoryCut_piecewiseZero_iff
    (I s : Finset (Fin n))
    (α : Fin n → ℝ)
    (β : ℝ)
    (hβ : 0 < Int.fract β)
    (x : Fin n → ℝ)
    (hα : ∀ j, j ∉ s → α j = 0) :
    s.piecewise x 0 ∈ gomory_mixed_integer_inequality I α β hβ ↔
      x ∈ gomory_mixed_integer_inequality I α β hβ := by
  rw [mem_gomory_mixed_integer_inequality_iff,
    mem_gomory_mixed_integer_inequality_iff]
  have hsum :
      ∑ j : Fin n,
          gomory_mixed_integer_inequality_coefficient I α β hβ j * s.piecewise x 0 j =
        ∑ j : Fin n,
          gomory_mixed_integer_inequality_coefficient I α β hβ j * x j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjs : j ∈ s
    · simp only [Finset.piecewise, hjs, ↓reduceIte]
    · have hcoefficient :
          gomory_mixed_integer_inequality_coefficient I α β hβ j = 0 :=
        gomoryCoeff_eq_zero_of_row_eq_zero I α β hβ j
          (hα j hjs)
      rw [hcoefficient]
      simp
  -- Both membership conditions are the same scalar inequality after the supported-sum rewrite.
  rw [hsum]

/-- The Gomory mixed-integer cut from rational tableau row `i` with positive fractional
right-hand side, using the first `p` coordinates as integer variables and extending the
nonbasic row coefficients by zero. -/
@[expose] def tableauRowGomoryCut
    (hp : p ≤ n)
    (B : Finset (Fin p))
    (barA : Matrix (Fin p) (Fin n) ℚ)
    (barb : Fin p → ℚ)
    (i : Fin p)
    (hfrac : 0 < Int.fract (barb i : ℝ)) : Set (Fin n → ℝ) :=
  prefixGomoryCut p
    ((CornerPolyhedron.cornerNonbasicIndices hp B).piecewise (fun j ↦ (barA i j : ℝ)) 0)
    (barb i : ℝ)
    hfrac

/-- The tableau row cut is the normalized Gomory mixed-integer inequality on the first `p`
coordinates, with the row coefficients extended by zero outside the nonbasic indices. -/
theorem tableauRowGomoryCut_eq_gomoryCut
    (hp : p ≤ n)
    (B : Finset (Fin p))
    (barA : Matrix (Fin p) (Fin n) ℚ)
    (barb : Fin p → ℚ)
    (i : Fin p)
    (hfrac : 0 < Int.fract (barb i : ℝ)) :
    tableauRowGomoryCut hp B barA barb i hfrac =
      gomory_mixed_integer_inequality
        (Finset.univ.filter fun j : Fin n ↦ j.1 < p)
        ((CornerPolyhedron.cornerNonbasicIndices hp B).piecewise (fun j ↦ (barA i j : ℝ)) 0)
        (barb i : ℝ)
        hfrac :=
  rfl

/-- A basic tableau row with positive fractional right-hand side defines a Gomory
mixed-integer cut containing the corner polyhedron. -/
theorem tableauRowGomoryCut_valid_for_corner
    (hp : p ≤ n)
    (B : Finset (Fin p))
    (barA : Matrix (Fin p) (Fin n) ℚ)
    (barb : Fin p → ℚ)
    {i : Fin p}
    (hi : i ∈ B)
    (hfrac : 0 < Int.fract (barb i : ℝ)) :
    CornerPolyhedron.cornerPolyhedron hp B barA barb ⊆
      tableauRowGomoryCut hp B barA barb i hfrac := by
  rw [CornerPolyhedron.cornerPolyhedronEqConvexHull,
    tableauRowGomoryCut_eq_gomoryCut]
  refine convexHull_min ?_ (gomoryCut_convex _ _ _ hfrac)
  intro x hx
  rw [CornerPolyhedron.memGomoryCornerRelaxationIff] at hx
  rcases hx with ⟨hx_equations, hx_integral, hx_nonnegative⟩
  let N : Finset (Fin n) := CornerPolyhedron.cornerNonbasicIndices hp B
  let I : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.1 < p
  let row : Fin n → ℝ := N.piecewise (fun j ↦ (barA i j : ℝ)) 0
  let xN : Fin n → ℝ := N.piecewise x 0
  obtain ⟨z, hz⟩ := (CornerPolyhedron.memMixedIntegerPrefixLatticeIff hp x).mp hx_integral i
  have hxN_equation : row ⬝ᵥ xN = (barb i : ℝ) - (z : ℝ) := by
    have hsupported :
        row ⬝ᵥ xN = ∑ j ∈ N, (barA i j : ℝ) * xN j := by
      simpa only [row] using
        piecewiseZero_dotProduct_eq_sum N (fun j ↦ (barA i j : ℝ)) xN
    have hprojected_sum :
        ∑ j ∈ N, (barA i j : ℝ) * xN j =
          ∑ j ∈ N, (barA i j : ℝ) * x j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [xN, Finset.piecewise, hj, ↓reduceIte]
    have htableau := hx_equations i hi
    have htableau' :
        x (Fin.castLE hp i) =
          (barb i : ℝ) - ∑ j ∈ N, (barA i j : ℝ) * x j := by
      simpa only [N] using htableau
    -- The integral basic value shifts the right-hand side of the nonbasic row equation.
    linarith [hsupported, hprojected_sum, htableau']
  have hxN_nonnegative : 0 ≤ xN := by
    intro j
    change (0 : ℝ) ≤ xN j
    by_cases hj : j ∈ N
    · have hj' : j ∈ CornerPolyhedron.cornerNonbasicIndices hp B := by
        simpa only [N] using hj
      simpa only [xN, Finset.piecewise, hj, ↓reduceIte] using hx_nonnegative j hj'
    · simp only [xN, Finset.piecewise, hj, ↓reduceIte, Pi.zero_apply, le_refl]
  have hxN_integral : ∀ j ∈ I, ∃ k : ℤ, xN j = (k : ℝ) := by
    intro j hj
    have hj' : j ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 < p) := by
      simpa only [I] using hj
    have hjlt : j.1 < p := (Finset.mem_filter.mp hj').2
    simpa only [xN] using
      piecewiseZero_integralOnPrefix hp N x hx_integral j hjlt
  have hxN_cut : xN ∈ gomory_mixed_integer_inequality I row (barb i : ℝ) hfrac :=
    gomoryCut_mem_of_shiftedRow I row (barb i : ℝ) xN
      hfrac z hxN_equation hxN_nonnegative hxN_integral
  have hrow_zero : ∀ j, j ∉ N → row j = 0 := by
    intro j hj
    simp only [row, Finset.piecewise, hj, ↓reduceIte, Pi.zero_apply]
  have hxN_cut' :
      N.piecewise x 0 ∈ gomory_mixed_integer_inequality I row (barb i : ℝ) hfrac := by
    simpa only [xN] using hxN_cut
  -- The Gomory functional ignores every coordinate removed by the nonbasic projection.
  have hx_cut : x ∈ gomory_mixed_integer_inequality I row (barb i : ℝ) hfrac :=
    (mem_gomoryCut_piecewiseZero_iff I N row (barb i : ℝ) hfrac x
      hrow_zero).mp hxN_cut'
  simpa only [I, row, N] using hx_cut

/-- The corner polyhedron lies in the normalized Gomory mixed-integer halfspace of any
basic tableau row with positive fractional right-hand side. The row is extended by zero
off the nonbasic indices, and the first `p` coordinates are treated as integer variables. -/
theorem gomoryCut_valid_for_corner
    (hp : p ≤ n)
    (B : Finset (Fin p))
    (barA : Matrix (Fin p) (Fin n) ℚ)
    (barb : Fin p → ℚ)
    {i : Fin p}
    (hi : i ∈ B)
    (hfrac : 0 < Int.fract (barb i : ℝ)) :
    CornerPolyhedron.cornerPolyhedron hp B barA barb ⊆
      gomory_mixed_integer_inequality
        (Finset.univ.filter fun j : Fin n ↦ j.1 < p)
        ((CornerPolyhedron.cornerNonbasicIndices hp B).piecewise (fun j ↦ (barA i j : ℝ)) 0)
        (barb i : ℝ)
        hfrac := by
  simpa [tableauRowGomoryCut_eq_gomoryCut hp B barA
    barb i hfrac] using
    tableauRowGomoryCut_valid_for_corner hp B barA barb hi hfrac

end ReasLib.Optimization.IntegerProgramming
