module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Ring

open scoped BigOperators

variable {n : ℕ}

/-- The Euclidean norm on `ℝ^n` is the square root of the sum of the coordinate squares. -/
public theorem euclideanSpace_norm_eq_sqrt_sum_sq (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ = √(∑ i, x i ^ (2 : ℕ)) := by
  simpa [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_eq x

@[expose] public section

noncomputable section

namespace EuclideanSpace

variable {ι : Type*} [Fintype ι]

/-- The Euclidean `ℓ¹` norm on a finite product, specializing to `ℝ^n` when `ι = Fin n`. -/
abbrev l1Norm (x : EuclideanSpace ℝ ι) : ℝ :=
  ‖WithLp.toLp 1 fun i ↦ x i‖

/-- The Euclidean `ℓ¹` norm is the finite sum of the coordinate absolute values. -/
@[simp] theorem l1Norm_eq_sum_abs (x : EuclideanSpace ℝ ι) :
    l1Norm x = ∑ i, |x i| := by
  rw [l1Norm, PiLp.norm_eq_sum]
  · simp
  · norm_num

end EuclideanSpace

/-- On the nonnegative orthant, the Euclidean norm is bounded by the sum of the coordinates. -/
lemma norm_le_sum_coords_of_nonneg
    {m : ℕ} {lam : EuclideanSpace ℝ (Fin m)} (hnonneg : ∀ i : Fin m, 0 ≤ lam i) :
    ‖lam‖ ≤ ∑ i, lam i := by
  have hsum_nonneg : 0 ≤ ∑ i, lam i := by
    exact Finset.sum_nonneg fun i hi ↦ hnonneg i
  have hcoord_le_sum : ∀ i : Fin m, lam i ≤ ∑ j, lam j := by
    intro i
    exact Finset.single_le_sum (fun j hj ↦ hnonneg j) (Finset.mem_univ i)
  have hsum_sq_le : ∑ i, lam i ^ (2 : ℕ) ≤ (∑ i, lam i) ^ (2 : ℕ) := by
    -- Each square `λ_i²` is bounded by `λ_i * ∑ j λ_j`, and summing gives `(\sum_i λ_i)^2`.
    calc
      ∑ i, lam i ^ (2 : ℕ) = ∑ i, lam i * lam i := by
        simp [pow_two]
      _ ≤ ∑ i, lam i * ∑ j, lam j := by
        refine Finset.sum_le_sum ?_
        intro i hi
        exact mul_le_mul_of_nonneg_left (hcoord_le_sum i) (hnonneg i)
      _ = (∑ i, lam i) * ∑ j, lam j := by
        rw [Finset.sum_mul]
      _ = (∑ i, lam i) ^ (2 : ℕ) := by
        ring
  -- Convert the Euclidean norm to the square-root formula and compare squares.
  rw [EuclideanSpace.norm_eq]
  refine (Real.sqrt_le_iff.mpr ?_)
  constructor
  · exact hsum_nonneg
  · simpa [Real.norm_eq_abs, abs_of_nonneg, hnonneg] using hsum_sq_le

/-- A function into finite-dimensional real Euclidean space has a limit along
a filter exactly when each coordinate function has a real limit along that filter. -/
theorem EuclideanSpace.exists_tendsto_iff_coordinates {ι : Type*} {n : ℕ}
    {F : Filter ι} (x : ι → EuclideanSpace ℝ (Fin n)) :
    (∃ l, Filter.Tendsto x F (nhds l)) ↔
      ∀ k : Fin n, ∃ r : ℝ, Filter.Tendsto (fun i => x i k) F (nhds r) := by
  classical
  let hHomeo :=
    PiLp.homeomorph (p := (2 : ENNReal)) (β := fun _ : Fin n => ℝ)
  have hlim (l : EuclideanSpace ℝ (Fin n)) :
      Filter.Tendsto x F (nhds l) ↔
        ∀ k : Fin n, Filter.Tendsto (fun i => x i k) F (nhds (l k)) := by
    constructor
    · intro hx
      have hxfun :
          Filter.Tendsto (fun i => hHomeo (x i)) F (nhds (hHomeo l)) :=
        hHomeo.continuous.continuousAt.tendsto.comp hx
      have hcoord := tendsto_pi_nhds.mp hxfun
      intro k
      simpa [hHomeo] using! hcoord k
    · intro hcoord
      have hxfun :
          Filter.Tendsto (fun i => hHomeo (x i)) F (nhds (hHomeo l)) :=
        tendsto_pi_nhds.mpr (by
          intro k
          simpa [hHomeo] using! hcoord k)
      have hx := hHomeo.symm.continuous.continuousAt.tendsto.comp hxfun
      simpa [hHomeo] using! hx
  constructor
  · rintro ⟨l, hl⟩ k
    exact ⟨l k, (hlim l).mp hl k⟩
  · intro hx
    choose r hr using hx
    let l : EuclideanSpace ℝ (Fin n) :=
      (WithLp.equiv (2 : ENNReal) (Fin n → ℝ)).symm r
    refine ⟨l, (hlim l).mpr ?_⟩
    intro k
    simpa [l] using hr k
