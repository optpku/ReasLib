/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Polytope
public import ReasLib.Optimization.Algorithms.ADMM.Period48.Support
public import ReasLib.Optimization.Algorithms.ADMM.ProjectionCycle
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum

/-!
# Euclidean realization of the period-48 projection cycle

A factor `S` with `Sᵀ S` equal to the period-48 Gram matrix turns the
coefficient vectors into Euclidean vertices and multiplier directions.
The inner products of their images are the Gram pairings used in the
support inequalities.

For each multiplier factor at or above the critical value, the realized
families form a projection cycle on the same two compact convex
polytopes. At the critical value, all second-block supports are strict.
In the first block the origin support is strict, and the only vanishing
nonself support at phase `i` is against phase `i - 10`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace ConsensusADMM.Period48.Realization

noncomputable section

/-- The realized first-block family `ηᵢ = S eᵢ`: the image of the first-block standard
basis coefficient vector under the Gram factor `S`. -/
def eta (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ) (i : ZMod 48) :
    EuclideanSpace ℝ (Fin 2 × Fin 48) :=
  WithLp.toLp 2 (S.mulVec (GramCycle.standardEta i))

/-- The realized first-block family is the image of the first-block standard basis
coefficient vector. -/
theorem eta_apply (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ) (i : ZMod 48) :
    eta S i = WithLp.toLp 2 (S.mulVec (GramCycle.standardEta i)) :=
  -- Definitional: the right-hand side is the defining body of `eta`.
  rfl

/-- The realized multiplier direction `wᵢ = γ₀⁻¹ S e₄₈₊ᵢ`: the image of the second-block
standard basis coefficient vector under `S`, scaled by the inverse of the multiplier
`γ₀` of the period-48 configuration. -/
def w (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ) (i : ZMod 48) :
    EuclideanSpace ℝ (Fin 2 × Fin 48) :=
  gammaZero⁻¹ • WithLp.toLp 2 (S.mulVec (GramCycle.standardNu i))

/-- The realized multiplier direction is the image of the scaled second-block coefficient
vector `γ₀⁻¹ e₄₈₊ᵢ`. -/
theorem w_apply (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ) (i : ZMod 48) :
    w S i = gammaZero⁻¹ • WithLp.toLp 2 (S.mulVec (GramCycle.standardNu i)) :=
  -- Definitional: the right-hand side is the defining body of `w`.
  rfl

/-- The realized residual `ρᵢ = wᵢ - wᵢ₋₁`. -/
def rho (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ) (i : ZMod 48) :
    EuclideanSpace ℝ (Fin 2 × Fin 48) :=
  w S i - w S (i - 1)

/-- The realized residual is the difference of consecutive realized multiplier
directions. -/
theorem rho_apply (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ) (i : ZMod 48) :
    rho S i = w S i - w S (i - 1) :=
  -- Definitional: the right-hand side is the defining body of `rho`.
  rfl

/-- The realized first-block vertex `ξᵢ = ηᵢ + ρᵢ`. -/
def xi (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ) (i : ZMod 48) :
    EuclideanSpace ℝ (Fin 2 × Fin 48) :=
  eta S i + rho S i

/-- The realized first-block vertex is the sum of the realized first-block family and the
realized residual. -/
theorem xi_apply (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ) (i : ZMod 48) :
    xi S i = eta S i + rho S i :=
  -- Definitional: the right-hand side is the defining body of `xi`.
  rfl

/-- The realized multiplier vertex `νᵢ(γ) = γ wᵢ`. -/
def nu (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ) (γ : ℝ) (i : ZMod 48) :
    EuclideanSpace ℝ (Fin 2 × Fin 48) :=
  γ • w S i

/-- The realized multiplier vertex is the realized multiplier direction scaled by the
multiplier factor. -/
theorem nu_apply (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ) (γ : ℝ)
    (i : ZMod 48) : nu S γ i = γ • w S i :=
  -- Definitional: the right-hand side is the defining body of `nu`.
  rfl

/-- The first realized hull: the convex hull of the origin and the realized first-block
vertices `ξᵢ`. -/
def xSet (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ) :
    Set (EuclideanSpace ℝ (Fin 2 × Fin 48)) :=
  convexHull ℝ (Set.insert 0 (Set.range (xi S)))

/-- The first realized hull is the convex hull of the origin and the realized first-block
vertices. -/
theorem xSet_def (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ) :
    xSet S = convexHull ℝ (Set.insert 0 (Set.range (xi S))) :=
  -- Definitional: the right-hand side is the defining body of `xSet`.
  rfl

/-- The second realized hull: the convex hull of the origin and the realized first-block
family `ηᵢ`. -/
def ySet (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ) :
    Set (EuclideanSpace ℝ (Fin 2 × Fin 48)) :=
  ProjectionCycle.ySet (eta S)

/-- The second realized hull is the convex hull of the origin and the realized first-block
family. -/
theorem ySet_def (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ) :
    ySet S = convexHull ℝ (Set.insert 0 (Set.range (eta S))) :=
  -- Definitional: the right-hand side is the defining body of `ySet`.
  rfl

/-- The realized multiplier direction is the image under `S` of the scaled second-block
coefficient vector `wᵢ = γ₀⁻¹ e₄₈₊ᵢ`. -/
theorem w_mulVec (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ) (i : ZMod 48) :
    w S i = WithLp.toLp 2 (S.mulVec (Coefficient.w i)) := by
  -- Unfold the two scaled directions, then push the scalar `γ₀⁻¹` out of the matrix
  -- action and out of the `WithLp.toLp` embedding.
  rw [w, Coefficient.w, Matrix.mulVec_smul, WithLp.toLp_smul]

/-- The realized residual is the image of the coefficient residual `ρᵢ = wᵢ - wᵢ₋₁`. -/
theorem rho_mulVec (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ) (i : ZMod 48) :
    rho S i = WithLp.toLp 2 (S.mulVec (Coefficient.rho i)) := by
  -- Distribute the difference through the matrix action and through the `WithLp` embedding.
  rw [rho, Coefficient.rho, w_mulVec, w_mulVec, Matrix.mulVec_sub, WithLp.toLp_sub]

/-- The realized first-block vertex is the image of the coefficient vertex
`ξᵢ = ηᵢ + ρᵢ`. -/
theorem xi_mulVec (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ) (i : ZMod 48) :
    xi S i = WithLp.toLp 2 (S.mulVec (Coefficient.xi i)) := by
  -- Distribute the sum through the matrix action and through the `WithLp` embedding.
  rw [xi, Coefficient.xi, eta_apply, rho_mulVec, Matrix.mulVec_add, WithLp.toLp_add]

/-- For a Gram factor `S` with `Sᵀ S = H`, the inner product of two realized vectors is
the Gram pairing of their coefficient vectors. -/
theorem inner_mulVec (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ)
    (factor : S.transpose * S = gramMatrix) (z y : (Fin 2 × Fin 48) → ℝ) :
    inner ℝ (WithLp.toLp 2 (S.mulVec z)) (WithLp.toLp 2 (S.mulVec y)) =
      dotProduct z (gramMatrix.mulVec y) := by
  -- Rewrite the Euclidean inner product of embedded vectors as a `dotProduct`, then
  -- move the first factor `S` across the pairing and reassociate it with the second.
  rw [EuclideanSpace.inner_toLp_toLp, star_trivial]
  rw [Matrix.dotProduct_mulVec (v := S.mulVec y) (A := S) (w := z)]
  rw [← Matrix.mulVec_transpose (A := S) (x := S.mulVec y)]
  rw [Matrix.mulVec_mulVec, factor]
  -- Both sides now pair the same `gramMatrix`-image with `z`, up to the symmetric order.
  exact dotProduct_comm _ _

/-- For a nonzero multiplier factor `γ`, the multiplier residual of `ν = γ w` is the fixed
realized residual `ρᵢ = γ⁻¹ (νᵢ - νᵢ₋₁)`. -/
theorem residual_eq (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ) (γ : ℝ)
    (gamma_ne_zero : γ ≠ 0) (i : ZMod 48) :
    ProjectionCycle.residual γ (nu S γ) i = rho S i := by
  -- Replace the generic multipliers `ν = γ w` by their affine values, factor the common
  -- `γ` out of the difference, and cancel it against `γ⁻¹` using `γ ≠ 0`.
  rw [ProjectionCycle.residual_apply, nu_apply, nu_apply, ← smul_sub, smul_smul,
    inv_mul_cancel₀ gamma_ne_zero, one_smul, rho]

/-- For a nonzero multiplier factor `γ`, the first projection-cycle vertex of the realized
data is the fixed realized vertex `ξᵢ = ηᵢ + ρᵢ`. -/
theorem xVertex_eq (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ) (γ : ℝ)
    (gamma_ne_zero : γ ≠ 0) (i : ZMod 48) :
    ProjectionCycle.xVertex γ (eta S) (nu S γ) i = xi S i := by
  -- The generic vertex is `ηᵢ` plus the generic residual, which is the realized `ρᵢ`.
  rw [ProjectionCycle.xVertex_apply, residual_eq S γ gamma_ne_zero i, xi]

/-- For a nonzero multiplier factor `γ`, the first supporting normal of the realized data is
the affine normal `aᵢ(γ) = ηᵢ₋₁ - γ wᵢ₋₁ - ξᵢ`. -/
theorem firstNormal_eq (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ) (γ : ℝ)
    (gamma_ne_zero : γ ≠ 0) (i : ZMod 48) :
    ProjectionCycle.firstNormal γ (eta S) (nu S γ) i =
      eta S (i - 1) - γ • w S (i - 1) - xi S i := by
  -- Expand the normal, evaluate `ν = γ w` at the predecessor phase, and identify the
  -- generic vertex with the realized vertex.
  rw [ProjectionCycle.firstNormal_apply, nu_apply, xVertex_eq S γ gamma_ne_zero i]

/-- For a nonzero multiplier factor `γ`, the second supporting normal of the realized data is
the affine normal `cᵢ(γ) = γ wᵢ₋₁ + ρᵢ`. -/
theorem secondNormal_eq (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ) (γ : ℝ)
    (gamma_ne_zero : γ ≠ 0) (i : ZMod 48) :
    ProjectionCycle.secondNormal γ (nu S γ) i = γ • w S (i - 1) + rho S i := by
  -- Expand the normal, evaluate `ν = γ w` at the predecessor phase, and identify the
  -- generic residual with the realized residual.
  rw [ProjectionCycle.secondNormal_apply, nu_apply, residual_eq S γ gamma_ne_zero i]

/-- For any matrix `S`, the convex hulls of the origin together with the respective
realized vertex families are compact convex polytopes. -/
theorem xSet_ySet_isCompactConvexPolytope
    (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ) :
    Set.IsCompactConvexPolytope (xSet S) ∧ Set.IsCompactConvexPolytope (ySet S) := by
  -- Both hulls are convex hulls of finite sets, namely the origin together with one
  -- of the two realized vertex families.
  rw [Realization.xSet_def, Realization.ySet_def]
  exact ⟨Set.Finite.isCompactConvexPolytope ((Set.finite_range (xi S)).insert 0),
    Set.Finite.isCompactConvexPolytope ((Set.finite_range (eta S)).insert 0)⟩

/-- On the critical half-line the generic projection-cycle hulls of the realized data
coincide with the two multiplier-independent realized hulls. -/
theorem xSet_ySet_eq
    (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ) (γ : ℝ)
    (lowerBound : criticalFactor ≤ γ) :
    ProjectionCycle.xSet γ (eta S) (nu S γ) = xSet S ∧
      ProjectionCycle.ySet (eta S) = ySet S := by
  have hγ : γ ≠ 0 := (criticalFactor_pos.trans_le lowerBound).ne'
  constructor
  -- The generic vertices are the realized vertices, so the two ranges agree.
  · rw [ProjectionCycle.xSet_def, Realization.xSet_def]
    -- The two ranges agree because the generic vertex at every phase is the realized
    -- vertex of the same phase.
    have hrange : Set.range (fun i => ProjectionCycle.xVertex γ (eta S) (nu S γ) i) =
        Set.range (xi S) := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i, (Realization.xVertex_eq S γ hγ i).symm⟩
      · rintro ⟨i, rfl⟩
        exact ⟨i, Realization.xVertex_eq S γ hγ i⟩
    rw [hrange]
  -- The second hull is definitionally the same convex hull.
  · rfl

/-- For a nonzero multiplier, the realized first-block supporting normal is the `S`-image of the coefficient
first normal. -/
lemma firstNormal_mulVec
    (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ) (γ : ℝ) (hγ : γ ≠ 0)
    (i : ZMod 48) :
    ProjectionCycle.firstNormal γ (eta S) (nu S γ) i =
      WithLp.toLp 2 (S.mulVec (Coefficient.firstNormal γ i)) := by
  -- Expand the realized normal and push the matrix action and the embedding through
  -- the affine combination defining `Coefficient.firstNormal`.
  rw [Realization.firstNormal_eq S γ hγ i, Realization.eta_apply, Realization.w_mulVec,
    Realization.xi_mulVec, Coefficient.firstNormal]
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, WithLp.toLp_sub, WithLp.toLp_smul]

/-- For a nonzero multiplier, the realized second-block supporting normal is the `S`-image of the coefficient
second normal. -/
lemma secondNormal_mulVec
    (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ) (γ : ℝ) (hγ : γ ≠ 0)
    (i : ZMod 48) :
    ProjectionCycle.secondNormal γ (nu S γ) i =
      WithLp.toLp 2 (S.mulVec (Coefficient.secondNormal γ i)) := by
  -- Expand the realized normal and push the matrix action and the embedding through
  -- the affine combination defining `Coefficient.secondNormal`.
  rw [Realization.secondNormal_eq S γ hγ i, Realization.w_mulVec, Realization.rho_mulVec,
    Coefficient.secondNormal]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, WithLp.toLp_add, WithLp.toLp_smul]

/-- The realized first-block vertex difference is the `S`-image of the coefficient
vertex difference. -/
lemma xi_sub_eq (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ) (i j : ZMod 48) :
    xi S i - xi S j = WithLp.toLp 2 (S.mulVec (Coefficient.xi i - Coefficient.xi j)) := by
  -- Distribute the matrix action and the embedding over both differences.
  rw [Realization.xi_mulVec S, Realization.xi_mulVec S, ← WithLp.toLp_sub,
    ← Matrix.mulVec_sub]

/-- The realized first-block family difference is the `S`-image of the coefficient
family difference. -/
lemma eta_sub_eq (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ) (i j : ZMod 48) :
    eta S i - eta S j = WithLp.toLp 2 (S.mulVec (GramCycle.standardEta i - GramCycle.standardEta j)) := by
  -- Distribute the matrix action and the embedding over both differences.
  rw [Realization.eta_apply S, Realization.eta_apply S, ← WithLp.toLp_sub,
    ← Matrix.mulVec_sub]

/-- For a Gram factor and a nonzero multiplier, the realized first-block origin support is the coefficient pairing of the
first-block normal against its vertex. -/
lemma inner_firstNormal_xi
    (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ)
    (factor : S.transpose * S = gramMatrix) (γ : ℝ) (hγ : γ ≠ 0) (i : ZMod 48) :
    inner ℝ (ProjectionCycle.firstNormal γ (eta S) (nu S γ) i) (xi S i) =
      dotProduct (Coefficient.normal 0 γ i) (gramMatrix.mulVec (Coefficient.vertex 0 i)) := by
  rw [firstNormal_mulVec S γ hγ i, Realization.xi_mulVec,
    Realization.inner_mulVec S factor, Coefficient.normal_zero, Coefficient.vertex_zero]

/-- For a Gram factor and a nonzero multiplier, the realized first-block edge pairing is the coefficient pairing of the
first-block normal against a vertex difference. -/
lemma inner_firstNormal_xi_sub
    (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ)
    (factor : S.transpose * S = gramMatrix) (γ : ℝ) (hγ : γ ≠ 0) (i j : ZMod 48) :
    inner ℝ (ProjectionCycle.firstNormal γ (eta S) (nu S γ) i) (xi S i - xi S j) =
      dotProduct (Coefficient.normal 0 γ i)
        (gramMatrix.mulVec (Coefficient.vertex 0 i - Coefficient.vertex 0 j)) := by
  rw [firstNormal_mulVec S γ hγ i, xi_sub_eq S i j,
    Realization.inner_mulVec S factor, Coefficient.normal_zero]
  simp only [Coefficient.vertex_zero]

/-- For a Gram factor and a nonzero multiplier, the realized second-block origin support is the coefficient pairing of the
second-block normal against its vertex. -/
lemma inner_secondNormal_eta
    (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ)
    (factor : S.transpose * S = gramMatrix) (γ : ℝ) (hγ : γ ≠ 0) (i : ZMod 48) :
    inner ℝ (ProjectionCycle.secondNormal γ (nu S γ) i) (eta S i) =
      dotProduct (Coefficient.normal 1 γ i) (gramMatrix.mulVec (Coefficient.vertex 1 i)) := by
  rw [secondNormal_mulVec S γ hγ i, Realization.eta_apply,
    Realization.inner_mulVec S factor, Coefficient.normal_one, Coefficient.vertex_one]

/-- For a Gram factor and a nonzero multiplier, the realized second-block edge pairing is the coefficient pairing of the
second-block normal against a vertex difference. -/
lemma inner_secondNormal_eta_sub
    (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ)
    (factor : S.transpose * S = gramMatrix) (γ : ℝ) (hγ : γ ≠ 0) (i j : ZMod 48) :
    inner ℝ (ProjectionCycle.secondNormal γ (nu S γ) i) (eta S i - eta S j) =
      dotProduct (Coefficient.normal 1 γ i)
        (gramMatrix.mulVec (Coefficient.vertex 1 i - Coefficient.vertex 1 j)) := by
  rw [secondNormal_mulVec S γ hγ i, eta_sub_eq S i j,
    Realization.inner_mulVec S factor, Coefficient.normal_one]
  simp only [Coefficient.vertex_one]

/-- For every Gram factor `S` with `Sᵀ S = H` and every multiplier factor on the critical
half-line, the realized families form a projection cycle. -/
theorem isProjectionCycle
    (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ)
    (factor : S.transpose * S = gramMatrix) (γ : ℝ)
    (lowerBound : criticalFactor ≤ γ) :
    ConsensusADMM.IsProjectionCycle γ (eta S) (nu S γ) := by
  have hγ : γ ≠ 0 := (criticalFactor_pos.trans_le lowerBound).ne'
  -- The coefficient-level nonnegativity table, repackaged as the pairing form.
  have h0 := (Coefficient.support_nonneg_iff_pairing γ 0).mp
    (Coefficient.allSupportsNonneg γ lowerBound 0)
  have h1 := (Coefficient.support_nonneg_iff_pairing γ 1).mp
    (Coefficient.allSupportsNonneg γ lowerBound 1)
  refine ⟨?_, ?_⟩
  · intro i
    refine ⟨?_, ?_⟩
    · rw [Realization.xVertex_eq S γ hγ, inner_firstNormal_xi S factor γ hγ i]
      exact h0.1 i
    · intro j hj
      rw [Realization.xVertex_eq S γ hγ, Realization.xVertex_eq S γ hγ,
        inner_firstNormal_xi_sub S factor γ hγ i j]
      exact h0.2 i j hj
  · intro i
    refine ⟨?_, ?_⟩
    · rw [inner_secondNormal_eta S factor γ hγ i]
      exact h1.1 i
    · intro j hj
      rw [inner_secondNormal_eta_sub S factor γ hγ i j]
      exact h1.2 i j hj

/-- For a Gram factor `S`, at the critical multiplier factor every second-block support
against the origin and every nonself phase is strictly positive. -/
theorem secondSupports_strict
    (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ)
    (factor : S.transpose * S = gramMatrix) :
    ∀ i, 0 < inner ℝ (ProjectionCycle.secondNormal criticalFactor
          (nu S criticalFactor) i) (eta S i) ∧
      ∀ j, j ≠ i →
        0 < inner ℝ (ProjectionCycle.secondNormal criticalFactor
          (nu S criticalFactor) i) (eta S i - eta S j) := by
  have hγ : criticalFactor ≠ 0 := criticalFactor_pos.ne'
  intro i
  refine ⟨?_, ?_⟩
  · rw [inner_secondNormal_eta S factor criticalFactor hγ i,
      ← Coefficient.support_eq_origin_pairing 1 criticalFactor i]
    exact lt_trans (by norm_num : (0 : ℝ) < 2) (Coefficient.two_lt_support_one_at_critical i 0)
  · intro j hj
    rw [inner_secondNormal_eta_sub S factor criticalFactor hγ i j,
      ← Coefficient.support_eq_diff_pairing 1 criticalFactor i j hj]
    exact lt_trans (by norm_num : (0 : ℝ) < 2) (Coefficient.two_lt_support_one_at_critical i (j - i))

/-- For a Gram factor `S`, at the critical multiplier factor every first-block support
against the origin is strictly positive. The only nonself support vanishing at phase
`i` is the one against phase `i - 10`. -/
theorem firstSupports_zero_iff
    (S : Matrix (Fin 2 × Fin 48) (Fin 2 × Fin 48) ℝ)
    (factor : S.transpose * S = gramMatrix) :
    ∀ i, 0 < inner ℝ (ProjectionCycle.firstNormal criticalFactor
          (eta S) (nu S criticalFactor) i) (xi S i) ∧
      ∀ j, j ≠ i →
        (inner ℝ (ProjectionCycle.firstNormal criticalFactor
            (eta S) (nu S criticalFactor) i) (xi S i - xi S j) = 0 ↔
          j = i - 10) := by
  have hγ : criticalFactor ≠ 0 := criticalFactor_pos.ne'
  intro i
  refine ⟨?_, ?_⟩
  · -- The origin test is a critical support at displacement zero, which exceeds `1/10`.
    rw [inner_firstNormal_xi S factor criticalFactor hγ i,
      ← Coefficient.support_eq_origin_pairing 0 criticalFactor i, Coefficient.supportCyclic 0 criticalFactor i 0]
    exact lt_trans (by norm_num : (0 : ℝ) < 1 / 10)
      (Coefficient.firstValueBound (0 : ZMod 48) (by decide))
  · intro j hj
    -- The nonself test is the `-10` displacement, the unique vanishing critical support.
    rw [inner_firstNormal_xi_sub S factor criticalFactor hγ i j,
      ← Coefficient.support_eq_diff_pairing 0 criticalFactor i j hj, Coefficient.supportCyclic 0 criticalFactor i (j - i)]
    change (Coefficient.supportAtCritical 0 (j - i) = 0 ↔ j = i - 10)
    rw [Coefficient.supportAtCritical_zero_eq_zero_iff]
    constructor
    · intro h
      rw [sub_eq_iff_eq_add] at h
      rw [sub_eq_add_neg, add_comm]
      exact h
    · intro h
      rw [sub_eq_iff_eq_add]
      rw [sub_eq_add_neg, add_comm] at h
      exact h

end

end ConsensusADMM.Period48.Realization
