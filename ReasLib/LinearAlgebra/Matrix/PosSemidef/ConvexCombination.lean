/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ReasLib.Analysis.Convex.QuadraticCombination

/-!
# A common convex combination of two quadratic forms

If at each vector at least one of two real matrix quadratic forms is nonnegative,
there is a single convex combination that is nonnegative at every vector. The proof
uses Helly's theorem on the interval of mixing weights. For symmetric matrices the
resulting matrix is positive semidefinite. The module also gives a formulation in
which the two forms are nonnegative on sets that cover the vector space.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 13.
-/

namespace Matrix

variable {ι : Type*} [Fintype ι]

/-- `quadraticEval M x` is the quadratic scalar `xᵀ M x`
written as a dot product against `M.mulVec x`. -/
private noncomputable def quadraticEval (M : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  dotProduct x (M.mulVec x)

/-- `goodParameterSet C D x` is the set of parameters
`t ∈ [0,1]` for which the quadratic form of `t • C + (1 - t) • D` is nonnegative at `x`. -/
private noncomputable def goodParameterSet (C D : Matrix ι ι ℝ) (x : ι → ℝ) : Set ℝ :=
  Set.Icc (0 : ℝ) 1 ∩ { t : ℝ | 0 ≤ quadraticEval (t • C + (1 - t) • D) x }

/-- Evaluating the quadratic form of the convex combination
matrix at a fixed vector is affine in the parameter `t`. -/
private lemma convexCombinationQuadratic_eval (C D : Matrix ι ι ℝ) (t : ℝ) (x : ι → ℝ) :
    quadraticEval (t • C + (1 - t) • D) x =
      t * quadraticEval C x + (1 - t) * quadraticEval D x := by
  -- Expand the matrix-vector action so the scalar affine dependence on `t` is explicit.
  simp [quadraticEval, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul]

/-- Each single-vector parameter set is nonempty because one
of the two endpoint matrices is already nonnegative at that vector. -/
private lemma goodParameterSet_nonempty
    (C D : Matrix ι ι ℝ)
    (h_nonneg :
      ∀ x : ι → ℝ, 0 ≤ quadraticEval C x ∨ 0 ≤ quadraticEval D x)
    (x : ι → ℝ) :
    (goodParameterSet C D x).Nonempty := by
  rcases h_nonneg x with hxC | hxD
  · refine ⟨1, ?_⟩
    constructor
    · simp
    · simpa [convexCombinationQuadratic_eval] using hxC
  · refine ⟨0, ?_⟩
    constructor
    · simp
    · simpa [convexCombinationQuadratic_eval] using hxD

/-- Each single-vector parameter set is compact because it is
a closed subset of the compact interval `[0,1]`. -/
private lemma goodParameterSet_compact (C D : Matrix ι ι ℝ) (x : ι → ℝ) :
    IsCompact (goodParameterSet C D x) := by
  set qC : ℝ := quadraticEval C x
  set qD : ℝ := quadraticEval D x
  have hEq :
      goodParameterSet C D x =
        Set.Icc (0 : ℝ) 1 ∩ { t : ℝ | 0 ≤ t * qC + (1 - t) * qD } := by
    ext t
    simp [goodParameterSet, qC, qD, convexCombinationQuadratic_eval]
  rw [hEq]
  have hcont : Continuous fun t : ℝ ↦ t * qC + (1 - t) * qD := by
    exact (continuous_id.mul continuous_const).add
      ((continuous_const.sub continuous_id).mul continuous_const)
  -- The affine inequality cuts out a closed half-line inside the compact interval `[0,1]`.
  exact IsCompact.of_isClosed_subset isCompact_Icc
    (isClosed_Icc.inter (isClosed_Ici.preimage hcont))
    fun _ ht ↦ ht.1

/-- Each single-vector parameter set is convex because the
defining inequality is affine in `t`. -/
private lemma goodParameterSet_convex (C D : Matrix ι ι ℝ) (x : ι → ℝ) :
    Convex ℝ (goodParameterSet C D x) := by
  set qC : ℝ := quadraticEval C x
  set qD : ℝ := quadraticEval D x
  have hEq :
      goodParameterSet C D x =
        Set.Icc (0 : ℝ) 1 ∩ { t : ℝ | 0 ≤ t * qC + (1 - t) * qD } := by
    ext t
    simp [goodParameterSet, qC, qD, convexCombinationQuadratic_eval]
  rw [hEq]
  refine (convex_Icc (0 : ℝ) 1).inter ?_
  intro a ha b hb u v hu hv huv
  simp only [Set.mem_ofPred_eq, smul_eq_mul] at ha hb ⊢
  -- The defining inequality is affine in the parameter, so it is preserved by convex mixtures.
  have h_affine :
      (u * a + v * b) * qC + (1 - (u * a + v * b)) * qD =
        u * (a * qC + (1 - a) * qD) + v * (b * qC + (1 - b) * qD) := by
    calc
      (u * a + v * b) * qC + (1 - (u * a + v * b)) * qD
          = (u * a + v * b) * qC + ((u + v) - (u * a + v * b)) * qD := by
              rw [huv]
      _ = u * (a * qC + (1 - a) * qD) + v * (b * qC + (1 - b) * qD) := by
            ring
  rw [h_affine]
  nlinarith

/-- Conjugating by a two-column matrix transports the ambient
quadratic evaluation to a literal `Fin 2` quadratic evaluation. -/
private lemma quadraticEval_mulVec_eq
    (C : Matrix ι ι ℝ) (P : Matrix ι (Fin 2) ℝ) (u : Fin 2 → ℝ) :
    quadraticEval C (P.mulVec u) = quadraticEval (P.transpose * C * P) u := by
  -- Rewrite the ambient quadratic form through the matrix-conjugation identity on `Fin 2`.
  simp [quadraticEval, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

/-- On the affine chart `![r, 1]`, a `Fin 2` quadratic form
expands to an explicit real quadratic polynomial. -/
private lemma quadraticEval_finTwo_line (M : Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ) :
    quadraticEval M ![r, 1] = M 0 0 * r ^ 2 + (M 0 1 + M 1 0) * r + M 1 1 := by
  -- Expand the `Fin 2` dot product and collect the coefficients of `r`.
  simp [quadraticEval, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- Evaluating on the first basis vector reads off the
`(0,0)` entry of a `Fin 2` matrix. -/
private lemma quadraticEval_finTwo_axisLeft (M : Matrix (Fin 2) (Fin 2) ℝ) :
    quadraticEval M ![1, 0] = M 0 0 := by
  -- The first basis vector kills every term except the top-left matrix entry.
  simp [quadraticEval, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Evaluating on the second basis vector reads off the
`(1,1)` entry of a `Fin 2` matrix. -/
private lemma quadraticEval_finTwo_axisRight (M : Matrix (Fin 2) (Fin 2) ℝ) :
    quadraticEval M ![0, 1] = M 1 1 := by
  -- The second basis vector kills every term except the bottom-right matrix entry.
  simp [quadraticEval, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Quadratic evaluation is homogeneous of degree `2`. -/
private lemma quadraticEval_smul (M : Matrix (Fin 2) (Fin 2) ℝ) (a : ℝ) (u : Fin 2 → ℝ) :
    quadraticEval M (a • u) = a ^ 2 * quadraticEval M u := by
  -- Pull the scalar through both vector slots of the quadratic evaluation.
  calc
    quadraticEval M (a • u) = dotProduct (a • u) (a • M.mulVec u) := by
      rw [quadraticEval, Matrix.mulVec_smul]
    _ = a * (a * dotProduct u (M.mulVec u)) := by
          simp [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    _ = a ^ 2 * quadraticEval M u := by
          simp [quadraticEval]
          ring_nf

/-- If the second coordinate vanishes, a `Fin 2` vector is a
scalar multiple of the first basis vector. -/
private lemma finTwo_eq_smul_axisLeft_of_second_eq_zero
    (u : Fin 2 → ℝ) (hu : u 1 = 0) :
    u = (u 0) • ![1, 0] := by
  -- Expanding the two coordinates shows that only the first basis direction remains.
  ext i
  fin_cases i <;> simp [hu]

/-- If the second coordinate is nonzero, a `Fin 2` vector is
a scalar multiple of a point on the affine chart `![r, 1]`. -/
private lemma finTwo_eq_smul_line_of_second_ne_zero
    (u : Fin 2 → ℝ) (hu : u 1 ≠ 0) :
    u = (u 1) • ![u 0 / u 1, 1] := by
  -- Normalize by the second coordinate so the remaining direction lies on the affine chart.
  ext i
  fin_cases i
  · have hmul : u 1 * (u 0 / u 1) = u 0 := by
      field_simp [hu]
    simp [hmul]
  · simp

/-- If at each vector at least one of two real two-dimensional matrix quadratic evaluations
is nonnegative, a single convex weight makes their combined evaluation nonnegative at every vector. -/
private lemma existsParameter_nonnegOnFinTwo
    (C D : Matrix (Fin 2) (Fin 2) ℝ)
    (h_nonneg :
      ∀ u : Fin 2 → ℝ, 0 ≤ quadraticEval C u ∨ 0 ≤ quadraticEval D u) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, ∀ u : Fin 2 → ℝ,
      0 ≤ quadraticEval (t • C + (1 - t) • D) u := by
  have h_axis :
      0 ≤ C 0 0 ∨ 0 ≤ D 0 0 := by
    -- The basis vector `![1, 0]` reads off the leading coefficients on the affine chart.
    simpa [quadraticEval_finTwo_axisLeft] using h_nonneg ![1, 0]
  have h_line :
      ∀ r : ℝ,
        0 ≤ C 0 0 * r ^ 2 + (C 0 1 + C 1 0) * r + C 1 1 ∨
          0 ≤ D 0 0 * r ^ 2 + (D 0 1 + D 1 0) * r + D 1 1 := by
    intro r
    -- On the affine chart `![r, 1]`, the matrix quadratic form becomes an explicit real
    -- quadratic polynomial in `r`.
    simpa [quadraticEval_finTwo_line] using h_nonneg ![r, 1]
  rcases Real.exists_convexCombination_nonneg_of_quadratics
      (aC := C 0 0) (bC := C 0 1 + C 1 0) (cC := C 1 1)
      (aD := D 0 0) (bD := D 0 1 + D 1 0) (cD := D 1 1)
      h_line h_axis with ⟨t, ht, ht_axis, ht_line⟩
  refine ⟨t, ht, ?_⟩
  intro u
  by_cases hu : u 1 = 0
  · have hu_axis : u = (u 0) • ![1, 0] :=
      finTwo_eq_smul_axisLeft_of_second_eq_zero u hu
    have h_axis_eval :
        0 ≤ quadraticEval (t • C + (1 - t) • D) ![1, 0] := by
      -- The leading-coefficient inequality is exactly the axis evaluation.
      simpa [quadraticEval_finTwo_axisLeft] using ht_axis
    -- After normalizing to the axis, homogeneity transfers the nonnegativity to `u`.
    rw [hu_axis, quadraticEval_smul]
    nlinarith [sq_nonneg (u 0), h_axis_eval]
  · have hu_line : u = (u 1) • ![u 0 / u 1, 1] :=
      finTwo_eq_smul_line_of_second_ne_zero u hu
    have h_cross :
        t * (C 0 1 + C 1 0) + (1 - t) * (D 0 1 + D 1 0) =
          (t * C 0 1 + (1 - t) * D 0 1) + (t * C 1 0 + (1 - t) * D 1 0) := by
      ring
    have h_line_eval :
        0 ≤ quadraticEval (t • C + (1 - t) • D) ![u 0 / u 1, 1] := by
      -- The real-quadratic companion theorem handles the normalized affine chart.
      simpa [quadraticEval_finTwo_line, h_cross, add_assoc, add_left_comm, add_comm] using
        ht_line (u 0 / u 1)
    -- Homogeneity now pushes the chart estimate back to the original vector.
    rw [hu_line, quadraticEval_smul]
    nlinarith [sq_nonneg (u 1), h_line_eval]

/-- The global Helly step only needs pairwise intersections of
the one-dimensional parameter sets. -/
private lemma existsParameter_nonnegOn_pair
    (C D : Matrix ι ι ℝ)
    (h_nonneg :
      ∀ x : ι → ℝ, 0 ≤ quadraticEval C x ∨ 0 ≤ quadraticEval D x)
    (x y : ι → ℝ) :
    (goodParameterSet C D x ∩ goodParameterSet C D y).Nonempty := by
  classical
  -- abandon the old `Submodule.span` restriction route and transport directly to
  -- the literal `Fin 2` problem built from the two columns `x` and `y`.
  let P : Matrix ι (Fin 2) ℝ := fun i ↦ ![x i, y i]
  have h_nonneg_finTwo :
      ∀ u : Fin 2 → ℝ,
        0 ≤ quadraticEval (P.transpose * C * P) u ∨
          0 ≤ quadraticEval (P.transpose * D * P) u := by
    intro u
    -- Push the ambient disjunction hypothesis through the conjugation identity.
    rw [← quadraticEval_mulVec_eq C P u, ← quadraticEval_mulVec_eq D P u]
    exact h_nonneg (P.mulVec u)
  rcases existsParameter_nonnegOnFinTwo (P.transpose * C * P) (P.transpose * D * P)
      h_nonneg_finTwo with ⟨t, ht, ht_nonneg⟩
  have hmul_basisLeft : P.mulVec ![1, 0] = x := by
    -- The first basis vector of `Fin 2` selects the first column `x`.
    ext i
    simp [P, Matrix.mulVec]
  have hmul_basisRight : P.mulVec ![0, 1] = y := by
    -- The second basis vector of `Fin 2` selects the second column `y`.
    ext i
    simp [P, Matrix.mulVec]
  have hconj_eval (u : Fin 2 → ℝ) :
      quadraticEval (t • (P.transpose * C * P) + (1 - t) • (P.transpose * D * P)) u =
        quadraticEval (t • C + (1 - t) • D) (P.mulVec u) := by
    -- Move the convex combination across the conjugation and then use the transport lemma.
    simpa [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      using
        (quadraticEval_mulVec_eq (C := t • C + (1 - t) • D) (P := P) (u := u)).symm
  refine ⟨t, ?_⟩
  constructor
  · refine ⟨ht, ?_⟩
    -- Evaluating the transported witness on `![1, 0]` returns the original vector `x`.
    simpa [goodParameterSet, hconj_eval, hmul_basisLeft] using ht_nonneg ![1, 0]
  · refine ⟨ht, ?_⟩
    -- Evaluating the transported witness on `![0, 1]` returns the original vector `y`.
    simpa [goodParameterSet, hconj_eval, hmul_basisRight] using ht_nonneg ![0, 1]

/-- Helly on the line only asks for nonempty intersections of
subfamilies of size at most `2`, so the finite-intersection input reduces to the `0`, `1`, and `2`
point cases. -/
private lemma goodParameterSet_finiteIntersection_two
    (C D : Matrix ι ι ℝ)
    (h_nonneg :
      ∀ x : ι → ℝ, 0 ≤ quadraticEval C x ∨ 0 ≤ quadraticEval D x) :
    ∀ I : Finset (ι → ℝ), I.card ≤ 2 → (⋂ x ∈ I, goodParameterSet C D x).Nonempty := by
  classical
  intro I hI
  have hI' : I.card ≤ 2 := by
    simpa using hI
  by_cases h0 : I.card = 0
  · have hIeq : I = ∅ := Finset.card_eq_zero.mp h0
    subst I
    -- The empty intersection is the whole parameter line.
    simp
  by_cases h1 : I.card = 1
  · obtain ⟨x, hIeq⟩ := Finset.card_eq_one.mp h1
    subst I
    -- A singleton subfamily is handled by the endpoint witness for that vector.
    simpa using goodParameterSet_nonempty C D h_nonneg x
  have h2 : I.card = 2 := by
    omega
  obtain ⟨x, y, hxy, hIeq⟩ := Finset.card_eq_two.mp h2
  subst I
  -- The only nontrivial Helly case is the dedicated two-point intersection lemma.
  simpa [Finset.mem_insert, Finset.mem_singleton, hxy, Set.inter_assoc, Set.inter_left_comm,
    Set.inter_comm] using existsParameter_nonnegOn_pair C D h_nonneg x y

/-- If at least one of two finite real matrix quadratic evaluations is nonnegative at each
vector, there is a single weight in the closed unit interval for which the convex combination
has nonnegative quadratic evaluation at every vector. -/
public theorem exists_convexCombination_quadratic_nonneg
    (C D : Matrix ι ι ℝ)
    (h_nonneg :
      ∀ x : ι → ℝ, 0 ≤ dotProduct x (C.mulVec x) ∨ 0 ≤ dotProduct x (D.mulVec x)) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : ι → ℝ,
      0 ≤ dotProduct x ((t • C + (1 - t) • D).mulVec x) := by
  -- Helly on the one-dimensional parameter space upgrades the finite-intersection input to a
  -- single parameter that works for every vector simultaneously.
  obtain ⟨t, ht⟩ :=
    Convex.helly_theorem_compact'
      (F := fun x : ι → ℝ ↦ goodParameterSet C D x)
      (h_convex := goodParameterSet_convex C D)
      (h_compact := goodParameterSet_compact C D)
      (h_inter := by
        intro I hI
        exact goodParameterSet_finiteIntersection_two C D h_nonneg I (by simpa using hI))
  have ht_all : ∀ x : ι → ℝ, t ∈ goodParameterSet C D x := by
    simpa using ht
  refine ⟨t, (ht_all 0).1, ?_⟩
  intro x
  exact (ht_all x).2

/-- If at least one of two finite real symmetric matrices has nonnegative quadratic evaluation
at each vector, some convex combination of the matrices is positive semidefinite. -/
public theorem exists_posSemidef_convexCombination_of_nonneg
    (C D : Matrix ι ι ℝ) (hC_symm : C.IsSymm) (hD_symm : D.IsSymm)
    (h_nonneg :
      ∀ x : ι → ℝ, 0 ≤ dotProduct x (C.mulVec x) ∨ 0 ≤ dotProduct x (D.mulVec x)) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, (t • C + (1 - t) • D).PosSemidef := by
  rcases exists_convexCombination_quadratic_nonneg C D h_nonneg with ⟨t, ht, ht_nonneg⟩
  refine ⟨t, ht, ?_⟩
  have hsymm : (t • C + (1 - t) • D).IsSymm := (hC_symm.smul t).add (hD_symm.smul (1 - t))
  have hherm : (t • C + (1 - t) • D).IsHermitian := by
    simpa [isHermitian_iff_isSymm] using hsymm
  -- Once the common parameter is found, the PSD conclusion is the standard matrix criterion.
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ ?_
  simpa only [star_trivial] using ht_nonneg x

/-- Two finite real symmetric matrices have a positive semidefinite convex combination if
their quadratic evaluations are nonnegative on respective sets covering the whole vector space. -/
public theorem exists_posSemidef_convexCombination_of_nonneg_on_cover
    (C D : Matrix ι ι ℝ) (hC_symm : C.IsSymm) (hD_symm : D.IsSymm)
    (A B : Set (ι → ℝ)) (h_cover : A ∪ B = Set.univ)
    (hC_nonneg : ∀ x ∈ A, 0 ≤ dotProduct x (C.mulVec x))
    (hD_nonneg : ∀ x ∈ B, 0 ≤ dotProduct x (D.mulVec x)) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, (t • C + (1 - t) • D).PosSemidef := by
  refine exists_posSemidef_convexCombination_of_nonneg C D hC_symm hD_symm ?_
  intro x
  have hx : x ∈ A ∪ B := by
    rw [h_cover]
    simp
  rcases hx with hxA | hxB
  · exact Or.inl (hC_nonneg x hxA)
  · exact Or.inr (hD_nonneg x hxB)

end Matrix
