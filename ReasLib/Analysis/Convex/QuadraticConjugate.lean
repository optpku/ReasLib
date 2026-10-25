/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import ReasLib.Analysis.Convex.Conjugate
public import ReasLib.Data.EReal.Function
public import ReasLib.Analysis.Matrix.QuadraticAffine
public import ReasLib.LinearAlgebra.Matrix.QuadraticAffine
public import ReasLib.Analysis.Matrix.PosDef
public import ReasLib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Real.StarOrdered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

open Matrix

noncomputable section

variable {n : ℕ}

/-- The affine set obtained by translating the range of a real matrix by a vector. -/
def quadratic_affine_range
    (A : Matrix (Fin n) (Fin n) ℝ) (b : (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | y - b ∈ LinearMap.range A.toEuclideanLin}

/-- A vector belongs to the translated range exactly when subtracting the translation
places it in the range of the matrix. -/
@[simp] theorem mem_quadratic_affine_range_iff
    (A : Matrix (Fin n) (Fin n) ℝ) (b y : (EuclideanSpace ℝ (Fin n))) :
    y ∈ quadratic_affine_range A b ↔ y - b ∈ LinearMap.range A.toEuclideanLin :=
  Iff.rfl

/-- For a positive-semidefinite quadratic-affine function, a range vector solving
the stationarity equation gives the finite value of the primal Fenchel conjugate. -/
theorem convex_quadratic_function_conjugate_eq_of_mem_quadratic_affine_range
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef) (b y x : (EuclideanSpace ℝ (Fin n))) (c : ℝ)
    (hx : x ∈ LinearMap.range A.toEuclideanLin) (hAx : A *ᵥ x = y - b) :
    conjugate_function_primal (fun z : (EuclideanSpace ℝ (Fin n)) ↦ (quadratic_affine_function A b c z : EReal)) y =
      (((1 / 2 : ℝ) * dotProduct (y - b) x - c : ℝ) : EReal) := by
  have _hx : x ∈ LinearMap.range A.toEuclideanLin := hx
  let ψ : (EuclideanSpace ℝ (Fin n)) → ℝ :=
    fun z ↦ (-(1 / 2 : ℝ)) * dotProduct z (A *ᵥ z) - dotProduct (b - y) z - c
  let φ : (EuclideanSpace ℝ (Fin n)) → ℝ :=
    fun z ↦ inner ℝ y z - quadratic_affine_function A b c z
  have hmaxPsi : IsMaxOn ψ Set.univ x := by
    rw [isMaxOn_univ_iff]
    intro z
    have hnonneg : 0 ≤ dotProduct (z - x) (A *ᵥ (z - x)) := by
      simpa using hA.dotProduct_mulVec_nonneg (z - x)
    have hhalf_nonneg : 0 ≤ (1 / 2 : ℝ) * dotProduct (z - x) (A *ᵥ (z - x)) := by
      nlinarith
    have hsquare :=
      rewrittenQuadraticObjective_completeSquare A b y c x z hA.isHermitian hAx
    -- Completing the square reduces maximality to PSD nonnegativity of the remainder.
    have hlePsi : ψ z ≤ ψ x := by
      have hrewrite :
          ψ z = ψ x - (1 / 2 : ℝ) * dotProduct (z - x) (A *ᵥ (z - x)) := by
        simpa [ψ] using hsquare
      calc
        ψ z = ψ x - (1 / 2 : ℝ) * dotProduct (z - x) (A *ᵥ (z - x)) := hrewrite
        _ ≤ ψ x := by
          nlinarith
    exact hlePsi
  have hmax : IsMaxOn φ Set.univ x := by
    rw [isMaxOn_univ_iff] at hmaxPsi ⊢
    intro z
    have hφz : φ z = ψ z := by
      dsimp [φ, ψ]
      rw [(show inner ℝ y z = dotProduct y z from by
        simpa [dotProduct_comm] using (EuclideanSpace.inner_eq_star_dotProduct y z)), quadraticAffineObjective_rewrite]
    have hφx : φ x = ψ x := by
      dsimp [φ, ψ]
      rw [(show inner ℝ y x = dotProduct y x from by
        simpa [dotProduct_comm] using (EuclideanSpace.inner_eq_star_dotProduct y x)), quadraticAffineObjective_rewrite]
    rw [hφz, hφx]
    exact hmaxPsi z
  have hsup :
      sSup (Set.range fun z : (EuclideanSpace ℝ (Fin n)) ↦
        (((inner ℝ y z : ℝ) : EReal) -
          (quadratic_affine_function A b c z : EReal))) =
        (φ x : EReal) := by
    -- The primal conjugate is the supremum of the affine-minus-quadratic objective.
    simpa [φ, EReal.coe_sub] using
      (erealSsupCoeRangeEq_iff_isMaxOn φ x).2 hmax
  have hvalue : φ x =
        (1 / 2 : ℝ) * dotProduct (y - b) x - c := by
    have hsub : b.ofLp - y.ofLp = -((y - b).ofLp) := by
      ext i
      simp
    -- Substitute the stationarity equation to collapse the quadratic expression.
    dsimp [φ]
    rw [(show inner ℝ y x = dotProduct y x from by
        simpa [dotProduct_comm] using (EuclideanSpace.inner_eq_star_dotProduct y x)), quadraticAffineObjective_rewrite, hAx, hsub,
      neg_dotProduct, dotProduct_comm x (y - b)]
    have hd : (y.ofLp - b.ofLp) ⬝ᵥ x.ofLp = (y - b).ofLp ⬝ᵥ x.ofLp := rfl
    rw [hd]
    ring_nf
  -- Evaluate the primal conjugate by identifying the supremum with the value at the maximizer.
  rw [conjugate_function_primal_apply, conjugate_function_apply]
  calc
    sSup (Set.range fun z : (EuclideanSpace ℝ (Fin n)) ↦
        (((inner ℝ y z : ℝ) : EReal) -
          (quadratic_affine_function A b c z : EReal))) =
        (φ x : EReal) :=
      hsup
    _ = (((1 / 2 : ℝ) * dotProduct (y - b) x - c : ℝ) : EReal) := by
      exact congrArg (fun t : ℝ ↦ (t : EReal)) hvalue

/-- Outside the translated matrix range, the primal Fenchel conjugate of a
positive-semidefinite quadratic-affine function equals positive infinity. -/
theorem QuadraticConjugate.eq_top_of_not_mem_range
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef) (b y : (EuclideanSpace ℝ (Fin n))) (c : ℝ)
    (hy : y ∉ quadratic_affine_range A b) :
    conjugate_function_primal (fun z : (EuclideanSpace ℝ (Fin n)) ↦ (quadratic_affine_function A b c z : EReal)) y = ⊤ := by
  have hsymm : A.toEuclideanLin.IsSymmetric :=
    (Matrix.isSymmetric_toEuclideanLin_iff).2 hA.isHermitian
  have hyRange : y - b ∉ LinearMap.range A.toEuclideanLin := by
    simpa [mem_quadratic_affine_range_iff] using hy
  obtain ⟨u, huRange, z, hzOrth, hydecomp⟩ :=
    (LinearMap.range A.toEuclideanLin).exists_add_mem_mem_orthogonal (y - b)
  have hzKer : z ∈ LinearMap.ker A.toEuclideanLin := by
    simpa [hsymm.orthogonal_range] using hzOrth
  have hAz : A *ᵥ z.ofLp = 0 := by
    simpa using congrArg WithLp.ofLp (LinearMap.mem_ker.mp hzKer)
  have hzNe : z ≠ 0 := by
    intro hzZero
    apply hyRange
    have hyEq : y - b = u := by
      simpa [hzZero] using hydecomp
    exact hyEq ▸ huRange
  have huz : dotProduct u z = 0 := by
    have huzInner : inner ℝ u z = 0 :=
      Submodule.inner_right_of_mem_orthogonal huRange hzOrth
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using huzInner
  have hyz : dotProduct (y - b) z = dotProduct z z := by
    -- The decomposition into range and orthogonal kernel parts isolates the positive slope.
    calc
      dotProduct (y - b) z = dotProduct (u + z) z := by rw [hydecomp]
      _ = dotProduct u z + dotProduct z z := by
        simp [add_dotProduct]
      _ = dotProduct z z := by rw [huz, zero_add]
  have hp : 0 < dotProduct (y - b) z := by
    have hzNonneg : 0 ≤ dotProduct z z := by
      simpa using (dotProduct_self_star_nonneg (z.ofLp : Fin n → ℝ))
    have hzNeZero : dotProduct z z ≠ 0 := by
      intro hzZero
      apply hzNe
      ext i
      simpa using congrArg (fun v : Fin n → ℝ ↦ v i) (dotProduct_self_eq_zero.mp hzZero)
    have hzPos : 0 < dotProduct z z := lt_of_le_of_ne hzNonneg hzNeZero.symm
    rwa [hyz]
  rw [conjugate_function_primal_apply, conjugate_function_apply, EReal.eq_top_iff_forall_lt]
  intro r
  let α : ℝ := (r + c + 1) / dotProduct (y - b) z
  have hα :
      α * dotProduct (y - b) z = r + c + 1 := by
    have hd : dotProduct (y - b) z ≠ 0 := hp.ne'
    calc
      α * dotProduct (y - b) z =
          ((r + c + 1) / dotProduct (y - b) z) * dotProduct (y - b) z := by
        rfl
      _ = r + c + 1 := by
        field_simp [hd]
  have hlt : r < α * dotProduct (y - b) z - c := by
    rw [hα]
    linarith
  have hobj :
      dotProduct y (α • z) - quadratic_affine_function A b c (α • z) =
        α * dotProduct (y - b) z - c := by
    -- Along a kernel ray, the objective becomes affine with positive slope.
    exact quadraticAffineObjective_on_kernel_ray A b y z c α hAz
  have hltE :
      (r : EReal) <
        (((dotProduct y (α • z) - quadratic_affine_function A b c (α • z) : ℝ) : EReal)) := by
    refine EReal.coe_lt_coe_iff.mpr ?_
    rw [hobj]
    exact hlt
  calc
    (r : EReal) <
        (((dotProduct y (α • z) - quadratic_affine_function A b c (α • z) : ℝ) : EReal)) :=
      hltE
    _ = (((inner ℝ y (α • z) : ℝ) : EReal) -
          (quadratic_affine_function A b c (α • z) : EReal)) := by
      rw [EReal.coe_sub, (show inner ℝ y (α • z) = dotProduct y (α • z) from by
        simpa [dotProduct_comm] using (EuclideanSpace.inner_eq_star_dotProduct y (α • z)))]
    _ ≤ sSup (Set.range fun x : (EuclideanSpace ℝ (Fin n)) ↦
        (((inner ℝ y x : ℝ) : EReal) -
          (quadratic_affine_function A b c x : EReal))) := by
      exact le_sSup ⟨α • z, rfl⟩

/-- The primal Fenchel conjugate of a positive-semidefinite quadratic-affine function
has its stationary value on the translated matrix range and equals positive infinity elsewhere. -/
theorem convex_quadratic_function_conjugate_eq
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef)
    (b y : (EuclideanSpace ℝ (Fin n))) (c : ℝ) :
    (y ∈ quadratic_affine_range A b →
      ∃ x : (EuclideanSpace ℝ (Fin n)),
        x ∈ LinearMap.range A.toEuclideanLin ∧
          A *ᵥ x = y - b ∧
          conjugate_function_primal (fun z : (EuclideanSpace ℝ (Fin n)) ↦ (quadratic_affine_function A b c z : EReal)) y =
            (((1 / 2 : ℝ) * dotProduct (y - b) x - c : ℝ) : EReal)) ∧
      (y ∉ quadratic_affine_range A b →
        conjugate_function_primal (fun z : (EuclideanSpace ℝ (Fin n)) ↦ (quadratic_affine_function A b c z : EReal)) y = ⊤) := by
  constructor
  · intro hy
    have hyRange : y - b ∈ LinearMap.range A.toEuclideanLin := by
      simpa [mem_quadratic_affine_range_iff] using hy
    rcases
        quadratic_positive_semidefinite_range_preimage_existsUnique A hA (y - b) hyRange with
      ⟨x, hx, _⟩
    refine ⟨x, hx.1, hx.2, ?_⟩
    -- Reuse the finite affine-range branch at the selected range witness.
    exact
      convex_quadratic_function_conjugate_eq_of_mem_quadratic_affine_range
        A hA b y x c hx.1 hx.2
  · intro hy
    -- Outside the affine range, the kernel-ray argument gives the `∞` branch directly.
    exact
      QuadraticConjugate.eq_top_of_not_mem_range
        A hA b y c hy

end
