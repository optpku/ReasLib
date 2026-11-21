module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Ring
public import ReasLib.LinearAlgebra.Dual.Basis

open Matrix
open scoped BigOperators RealInnerProductSpace

variable {n : ℕ}

/-- The Euclidean norm on `ℝ^n` is the square root of the sum of the coordinate squares. -/
public theorem euclideanSpace_norm_eq_sqrt_sum_sq (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ = √(∑ i, x i ^ (2 : ℕ)) := by
  simpa [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_eq x

/-- The standard inner product on `EuclideanSpace ℝ (Fin n)` is the textbook dot product. -/
public theorem euclideanSpace_inner_eq_sum_mul (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, y⟫ = ∑ i, x i * y i := by
  simpa [dotProduct, mul_comm] using EuclideanSpace.inner_eq_star_dotProduct x y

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

/-- For a real basis indexed by `Fin n`, the module duality pairing is the
Euclidean inner product of the dual-basis and primal-basis coordinate vectors. -/
public theorem Module.dualPairing_eq_basis_inner {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (B : Basis (Fin n) ℝ E) (s : Dual ℝ E) (x : E) :
    Module.dualPairing ℝ E s x =
      inner ℝ ((EuclideanSpace.equiv (Fin n) ℝ).symm (B.dualBasis.equivFun s))
        ((EuclideanSpace.equiv (Fin n) ℝ).symm (B.equivFun x)) := by
  have hdual : (fun i : Fin n ↦ s (B i)) = B.dualBasis.equivFun s := by
    ext i
    rw [Basis.dualBasis_equivFun]
  calc
    Module.dualPairing ℝ E s x = (fun i : Fin n ↦ s (B i)) ⬝ᵥ B.equivFun x :=
      Module.dualPairing_eq_basis_dotProduct B s x
    _ = B.dualBasis.equivFun s ⬝ᵥ B.equivFun x := by
      rw [hdual]
    _ = inner ℝ ((EuclideanSpace.equiv (Fin n) ℝ).symm (B.dualBasis.equivFun s))
          ((EuclideanSpace.equiv (Fin n) ℝ).symm (B.equivFun x)) := by
      have hinner :
          ∀ u v : EuclideanSpace ℝ (Fin n), inner ℝ u v = u ⬝ᵥ v := fun u v ↦ by
            simpa [dotProduct_comm] using (EuclideanSpace.inner_eq_star_dotProduct u v)
      rw [hinner]
      simp [EuclideanSpace.equiv]

/-- The finite-dimensional real Cauchy--Schwarz inequality for coordinate vectors. -/
lemma cauchySchwarz_fin (n : ℕ) (x y : Fin n → ℝ) :
    (∑ k : Fin n, x k * y k) ^ 2 ≤
      (∑ k : Fin n, (x k) ^ 2) * (∑ k : Fin n, (y k) ^ 2) := by
  classical
  set u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  set v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 y
  have hcs := real_inner_mul_inner_self_le (x := u) (y := v)
  have hinner :
      inner (𝕜 := ℝ) u v = ∑ k : Fin n, x k * y k := by
    simpa [u, v, dotProduct, mul_comm] using
      (EuclideanSpace.inner_toLp_toLp (𝕜 := ℝ) (ι := Fin n) x y)
  have hnormx :
      ‖u‖ ^ 2 = ∑ k : Fin n, (x k) ^ 2 := by
    simpa [u, Real.norm_eq_abs] using
      (EuclideanSpace.norm_sq_eq (𝕜 := ℝ) (n := Fin n) u)
  have hnormy :
      ‖v‖ ^ 2 = ∑ k : Fin n, (y k) ^ 2 := by
    simpa [v, Real.norm_eq_abs] using
      (EuclideanSpace.norm_sq_eq (𝕜 := ℝ) (n := Fin n) v)
  have hcs' :
      (∑ k : Fin n, x k * y k) * (∑ k : Fin n, x k * y k) ≤
        (∑ k : Fin n, (x k) ^ 2) * (∑ k : Fin n, (y k) ^ 2) := by
    simpa [hinner, hnormx, hnormy] using hcs
  simpa [pow_two] using hcs'

/-- The coordinate formula for Euclidean distance on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def euclideanStandardDist (n : ℕ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (∑ k : Fin n, (x k - y k) ^ 2)

/-- The coordinate Euclidean distance equals the metric distance. -/
lemma euclideanStandardDist_eq_dist (n : ℕ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    euclideanStandardDist n x y = dist x y := by
  classical
  have hnorm :
      ‖x - y‖ ^ 2 = ∑ k : Fin n, (x k - y k) ^ 2 := by
    simpa [Real.norm_eq_abs] using
      (EuclideanSpace.norm_sq_eq (𝕜 := ℝ) (n := Fin n) (x - y))
  calc
    euclideanStandardDist n x y = Real.sqrt (∑ k : Fin n, (x k - y k) ^ 2) := rfl
    _ = Real.sqrt (‖x - y‖ ^ 2) := by simpa using congrArg Real.sqrt hnorm.symm
    _ = |‖x - y‖| := by simp
    _ = ‖x - y‖ := by simp [abs_of_nonneg (norm_nonneg _)]
    _ = dist x y := by simp [dist_eq_norm]

/-- The coordinate Euclidean distance satisfies the triangle inequality. -/
lemma euclideanStandardDist_triangle (n : ℕ)
    (x y z : EuclideanSpace ℝ (Fin n)) :
    euclideanStandardDist n x z ≤
      euclideanStandardDist n x y + euclideanStandardDist n y z := by
  simpa [euclideanStandardDist_eq_dist] using (dist_triangle x y z)
