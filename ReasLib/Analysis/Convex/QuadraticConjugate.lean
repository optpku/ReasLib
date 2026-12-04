/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.Analysis.Convex.Conjugate
public import ReasLib.Data.EReal.Function
public import ReasLib.Analysis.Matrix.QuadraticAffine
public import ReasLib.LinearAlgebra.Matrix.QuadraticAffine
public import ReasLib.Analysis.Matrix.PosDef
public import ReasLib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Fenchel conjugates of quadratic-affine functions

For a positive semidefinite matrix `A`, the Fenchel conjugate of
`x ↦ (1 / 2) * xᵀAx + bᵀx + c` is finite on the translated range
`b + range A`. There its value is `(1 / 2) * ⟪y - b, x⟫ - c` for a
range vector `x` solving `Ax = y - b`. Outside that translated range the
value is positive infinity. When `A` is positive definite, the inverse
matrix gives a maximizer and an explicit conjugate formula at every `y`.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 4.
-/

@[expose] public section

open Matrix
open InnerProductSpace (toDualMap)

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

section

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
-- Local declaration justification (source-local notation): E abbreviates the finite-coordinate vector type used uniformly by this API.
local notation "E" => ι → ℝ

/-- A positive-definite quadratic objective has a greatest value at the inverse solve point. -/
lemma rewrittenQuadraticObjective_isGreatest_of_posDef
    (A : Matrix ι ι ℝ) (hA : A.PosDef) (b y : E) (c : ℝ) :
    IsGreatest
      (Set.range fun z : E ↦
        (-(1 / 2 : ℝ)) * dotProduct z (A *ᵥ z) - dotProduct (b - y) z - c)
      ((-(1 / 2 : ℝ)) * dotProduct (A⁻¹ *ᵥ (y - b)) (A *ᵥ (A⁻¹ *ᵥ (y - b))) -
        dotProduct (b - y) (A⁻¹ *ᵥ (y - b)) - c) := by
  let _ : Invertible A := hA.isUnit.invertible
  let xStar : E := A⁻¹ *ᵥ (y - b)
  have hxStar : A *ᵥ xStar = y - b := by
    -- The explicit maximizer solves the linear stationarity equation by matrix inversion.
    calc
      A *ᵥ xStar = A *ᵥ (A⁻¹ *ᵥ (y - b)) := by
        rfl
      _ = (A * A⁻¹) *ᵥ (y - b) := by
        rw [Matrix.mulVec_mulVec]
      _ = (1 : Matrix ι ι ℝ) *ᵥ (y - b) := by
        rw [Matrix.mul_inv_of_invertible]
      _ = y - b := by
        rw [Matrix.one_mulVec]
  refine ⟨?_, ?_⟩
  · exact ⟨xStar, rfl⟩
  · rintro _ ⟨x, rfl⟩
    have hnonneg : 0 ≤ dotProduct (x - xStar) (A *ᵥ (x - xStar)) := by
      simpa using hA.posSemidef.dotProduct_mulVec_nonneg (x - xStar)
    have hhalf_nonneg : 0 ≤ (1 / 2 : ℝ) * dotProduct (x - xStar) (A *ᵥ (x - xStar)) := by
      nlinarith
    have hsquare :=
      rewrittenQuadraticObjective_completeSquare A b y c xStar x hA.isHermitian hxStar
    -- The complete-square identity reduces the upper-bound claim to nonnegativity.
    linarith

/-- Evaluating the Fenchel conjugate of `quadratic_affine_function A b c` at `y` gives the
defining `sSup` of the values `yᵀ x - (1 / 2) xᵀ A x - bᵀ x - c`. -/
theorem quadratic_affine_function_conjugate_apply (A : Matrix ι ι ℝ)
    (b y : E) (c : ℝ) :
    conjugate_function (fun x : E ↦ (quadratic_affine_function A b c x : EReal))
        (dotProductEquiv ℝ ι y) =
      sSup (Set.range fun x : E ↦
        ((dotProduct y x - quadratic_affine_function A b c x : ℝ) : EReal)) := by
  -- Compare the two defining suprema by identifying the dual pairing with `dotProduct`.
  rw [conjugate_function_apply]
  apply congrArg sSup
  ext r
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨x, ?_⟩
    simp [dotProductEquiv]
  · rintro ⟨x, rfl⟩
    refine ⟨x, ?_⟩
    simp [dotProductEquiv]

-- Regroup the affine terms in the defining conjugate supremum by distributivity.
/-- The conjugate of a quadratic-affine function is the supremum of its normalized
affine-minus-quadratic objective. -/
theorem quadratic_affine_function_conjugate_apply_rewrite (A : Matrix ι ι ℝ)
    (b y : E) (c : ℝ) :
    conjugate_function (fun x : E ↦ (quadratic_affine_function A b c x : EReal))
        (dotProductEquiv ℝ ι y) =
      sSup (Set.range fun x : E ↦
        (((-(1 / 2 : ℝ)) * dotProduct x (A *ᵥ x) - dotProduct (b - y) x - c : ℝ) :
          EReal)) := by
  -- Rewrite the range pointwise using the normalized quadratic objective.
  rw [quadratic_affine_function_conjugate_apply]
  apply congrArg sSup
  ext r
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨x, ?_⟩
    exact congrArg (fun t : ℝ ↦ (t : EReal)) (quadraticAffineObjective_rewrite A b y x c).symm
  · rintro ⟨x, rfl⟩
    refine ⟨x, ?_⟩
    exact congrArg (fun t : ℝ ↦ (t : EReal)) (quadraticAffineObjective_rewrite A b y x c)

-- Apply the supremum/maximizer equivalence to the normalized objective.
/-- Equality between the quadratic conjugate and the normalized objective at a point
is equivalent to that point being a global maximizer. -/
theorem quadratic_affine_function_conjugate_eq_iff_isMaxOn
    (A : Matrix ι ι ℝ) (b y : E) (c : ℝ) (x : E) :
    conjugate_function (fun z : E ↦ (quadratic_affine_function A b c z : EReal))
        (dotProductEquiv ℝ ι y) =
      (((-(1 / 2 : ℝ)) * dotProduct x (A *ᵥ x) - dotProduct (b - y) x - c : ℝ) : EReal) ↔
      IsMaxOn
        (fun z : E ↦
          (-(1 / 2 : ℝ)) * dotProduct z (A *ᵥ z) - dotProduct (b - y) z - c)
        Set.univ x := by
  -- Pass from the rewritten `sSup` formula to the standard `IsMaxOn` characterization.
  rw [quadratic_affine_function_conjugate_apply_rewrite]
  simpa using
    erealSsupCoeRangeEq_iff_isMaxOn
      (fun z : E ↦ (-(1 / 2 : ℝ)) * dotProduct z (A *ᵥ z) - dotProduct (b - y) z - c) x

-- Combine the normalized conjugate formula with positive-definite attainment of the objective.
/-- For a positive-definite matrix, the quadratic-affine conjugate attains its
maximum at the inverse linear solve and the normalized objective has a greatest value there. -/
theorem quadratic_affine_function_conjugate_attainsMaximum
    (A : Matrix ι ι ℝ) (hA : A.PosDef) (b y : E) (c : ℝ) :
    ∃ x : E,
      conjugate_function (fun z : E ↦ (quadratic_affine_function A b c z : EReal))
          (dotProductEquiv ℝ ι y) =
        (((-(1 / 2 : ℝ)) * dotProduct x (A *ᵥ x) - dotProduct (b - y) x - c : ℝ) : EReal) ∧
      IsGreatest
        (Set.range fun z : E ↦
          (-(1 / 2 : ℝ)) * dotProduct z (A *ᵥ z) - dotProduct (b - y) z - c)
        ((-(1 / 2 : ℝ)) * dotProduct x (A *ᵥ x) - dotProduct (b - y) x - c) := by
  let x : E := A⁻¹ *ᵥ (y - b)
  have hgreatest := rewrittenQuadraticObjective_isGreatest_of_posDef A hA b y c
  have hmax :
      IsMaxOn
        (fun z : E ↦
          (-(1 / 2 : ℝ)) * dotProduct z (A *ᵥ z) - dotProduct (b - y) z - c)
        Set.univ x := by
    -- Turn the range-level greatest-element certificate into the pointwise max condition.
    rw [isMaxOn_univ_iff]
    intro z
    exact hgreatest.2 (Set.mem_range_self z)
  refine ⟨x, ?_, ?_⟩
  · -- The local argmax bridge identifies the conjugate value with the objective at `x`.
    exact (quadratic_affine_function_conjugate_eq_iff_isMaxOn A b y c x).2 hmax
  · simpa [x] using hgreatest


/-! Explicit Euclidean positive-definite quadratic conjugate results. -/

/-- A real-valued range has supremum equal to its value at `x` exactly when `x`
is a global maximizer on the universal set. -/
theorem ereal_sSup_coe_range_eq_iff_isMaxOn_univ
    {α : Type*} (φ : α → ℝ) (x : α) :
    sSup (Set.range fun z : α ↦ ((φ z : ℝ) : EReal)) = (φ x : EReal) ↔
      IsMaxOn φ Set.univ x := by
  rw [isMaxOn_univ_iff]
  constructor
  · intro hs z
    have hz : ((φ z : ℝ) : EReal) ≤ sSup (Set.range fun w : α ↦ ((φ w : ℝ) : EReal)) :=
      le_sSup (Set.mem_range_self z)
    rw [hs] at hz
    exact EReal.coe_le_coe_iff.mp hz
  · intro hx
    apply le_antisymm
    · refine sSup_le ?_
      rintro _ ⟨z, rfl⟩
      exact EReal.coe_le_coe_iff.mpr (hx z)
    · exact le_sSup (Set.mem_range_self x)

/-- For a positive-definite matrix, the normalized quadratic objective on Euclidean
space is maximized at the inverse solve point. -/
theorem strictly_convex_quadratic_conjugate_isMaxOn {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (b y : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (hA : A.PosDef) :
    IsMaxOn
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        (-(1 / 2 : ℝ)) * dotProduct x.ofLp (A *ᵥ x.ofLp) - dotProduct (b - y).ofLp x.ofLp - c)
      Set.univ
      (Matrix.toEuclideanLin (A⁻¹) (y - b)) := by
  have hgreatest := rewrittenQuadraticObjective_isGreatest_of_posDef A hA b.ofLp y.ofLp c
  rw [isMaxOn_univ_iff]
  intro z
  simpa [Matrix.toLpLin_apply] using hgreatest.2 (Set.mem_range_self z.ofLp)

/-- The Fenchel conjugate of a positive-definite quadratic-affine function has the
explicit inverse-matrix value on Euclidean space. -/
theorem strictly_convex_quadratic_conjugate_eq {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (b y : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (hA : A.PosDef) :
    conjugate_function_primal (fun x : EuclideanSpace ℝ (Fin n) ↦
        (quadratic_affine_function A b.ofLp c x.ofLp : EReal)) y =
      (((1 / 2 : ℝ) * dotProduct (y - b).ofLp
          (Matrix.toEuclideanLin (A⁻¹) (y - b)).ofLp - c : ℝ) : EReal) := by
  let xStar : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin (A⁻¹) (y - b)
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ (-(1 / 2 : ℝ)) * dotProduct x.ofLp (A *ᵥ x.ofLp) - dotProduct (b - y).ofLp x.ofLp - c
  let φ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ inner ℝ y x - quadratic_affine_function A b.ofLp c x.ofLp
  have hmaxPsi : IsMaxOn ψ Set.univ xStar := by
    simpa [ψ, xStar] using strictly_convex_quadratic_conjugate_isMaxOn A b y c hA
  have hφ : ∀ z : EuclideanSpace ℝ (Fin n), φ z = ψ z := by
    intro z
    dsimp [φ, ψ]
    rw [show inner ℝ y z = dotProduct y.ofLp z.ofLp by
      simpa [dotProduct_comm] using (EuclideanSpace.inner_eq_star_dotProduct (x := y) (y := z))]
    simpa using (quadraticAffineObjective_rewrite A b.ofLp y.ofLp z.ofLp c)
  have hmax : IsMaxOn φ Set.univ xStar := by
    rw [isMaxOn_univ_iff] at hmaxPsi ⊢
    intro z
    rw [hφ z, hφ xStar]
    exact hmaxPsi z
  have hsup :
      sSup (Set.range fun z : EuclideanSpace ℝ (Fin n) ↦
        (((inner ℝ y z : ℝ) : EReal) -
          (quadratic_affine_function A b.ofLp c z.ofLp : EReal))) = (φ xStar : EReal) := by
    simpa [φ, EReal.coe_sub] using
      (ereal_sSup_coe_range_eq_iff_isMaxOn_univ (φ := φ) (x := xStar)).2 hmax
  have hxStar : A *ᵥ xStar.ofLp = (y - b).ofLp := by
    let _ : Invertible A := hA.isUnit.invertible
    simpa [xStar, Matrix.toLpLin_apply] using
      (show A *ᵥ (Matrix.toEuclideanLin (A⁻¹) (y - b)).ofLp = (y - b).ofLp by
        ext i
        simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec])
  have hvalue : φ xStar = (1 / 2 : ℝ) * dotProduct (y - b).ofLp xStar.ofLp - c := by
    rw [hφ xStar]
    dsimp [ψ]
    have hsub : b.ofLp - y.ofLp = -((y.ofLp - b.ofLp)) := by ext i; simp
    rw [hsub, hxStar, neg_dotProduct, dotProduct_comm xStar.ofLp (y - b).ofLp]
    have hd : (y - b).ofLp = y.ofLp - b.ofLp := rfl
    rw [hd]
    ring
  rw [conjugate_function_primal_apply, conjugate_function_apply]
  have hsupDual :
      sSup (Set.range fun z : EuclideanSpace ℝ (Fin n) ↦
        ((((toDualMap ℝ (EuclideanSpace ℝ (Fin n)) y) z : ℝ) : EReal) -
          (quadratic_affine_function A b.ofLp c z.ofLp : EReal))) = (φ xStar : EReal) := by
    simpa [InnerProductSpace.toDualMap_apply_apply, real_inner_comm] using hsup
  calc
    _ = (φ xStar : EReal) := hsupDual
    _ = (((1 / 2 : ℝ) * dotProduct (y - b).ofLp xStar.ofLp - c : ℝ) : EReal) := congrArg (fun t : ℝ => (t : EReal)) hvalue
    _ = (((1 / 2 : ℝ) * dotProduct (y - b).ofLp
          (Matrix.toEuclideanLin A⁻¹ (y - b)).ofLp - c : ℝ) : EReal) := by simp [xStar]

end
