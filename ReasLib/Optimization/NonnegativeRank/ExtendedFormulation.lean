/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.ExtendedFormulation
public import ReasLib.Optimization.NonnegativeRank.SlackMatrix
public import ReasLib.Optimization.NonnegativeRank.RectangleCover
import ReasLib.Optimization.ExtendedFormulation.Compression

/-!
# Nonnegative rank and extended formulations

`IsNonnegativeRankOfPolytope` witnesses the nonnegative rank of a polytope
using a facet slack matrix and assigns rank zero to a singleton. The
nonnegative rank and rectangle covering number of a facet slack matrix give
lower bounds on the number of rows in a mixed linear extended formulation.

Conversely, a nonnegative factorization with left factor `F` gives a lift
`A x + F z = b` with `z ≥ 0`. After compression, both the total number of
rows and the total number of variables are bounded by the nonnegative rank
plus the ambient dimension.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Sections 4.10 and 4.10.1.
-/

public section

open scoped BigOperators Matrix NonnegativeRankNotation

universe u v w

/-- `t` is witnessed as the nonnegative rank of `P` when `P` is a singleton
and `t = 0`, or when a facet-defining inequality presentation and a finite generating family
for `P` yield a slack matrix with nonnegative rank `t`. -/
@[expose] def IsNonnegativeRankOfPolytope
    {n : ℕ}
    (P : Set (Fin n → ℝ))
    (t : ℕ) : Prop :=
  (∃ x : Fin n → ℝ, P = {x} ∧ t = 0) ∨
    ∃ m p : ℕ,
      ∃ A : Matrix (Fin m) (Fin n) ℝ,
        ∃ b : Fin m → ℝ,
          ∃ vertices : Fin p → Fin n → ℝ,
              ∃ hP_vertices : P = convexHull ℝ (Set.range vertices),
              ∃ hP_system : P = primal_feasible_region A b,
                (∀ i : Fin m, facet_defining_inequality P (A i) (b i)) ∧
                  let hvertices :=
                    vertices_feasible_of_polytope_description P A b vertices hP_vertices hP_system
                  let S : Matrix.Nonnegative (Fin m) (Fin p) ℝ :=
                    ⟨slack_matrix A b vertices, slack_matrix_nonneg hvertices⟩
                  rank₊ S = t

/-- If `P` is the convex hull of the given finite family and is described by the
given facet-defining inequalities, their slack matrix has nonnegative rank at most the total
number of equality and inequality rows in any mixed linear extended formulation of `P`. -/
theorem nonnegative_rank_le_extended_formulation_constraint_count
    {m n p : ℕ}
    {ρ : Type u} {σ : Type v} {κ : Type w}
    [Fintype ρ] [Fintype σ] [Fintype κ]
    (P : Set (Fin n → ℝ))
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (vertices : Fin p → Fin n → ℝ)
    (Aeq : Matrix ρ (Fin n) ℝ)
    (Beq : Matrix ρ κ ℝ)
    (beq : ρ → ℝ)
    (Aineq : Matrix σ (Fin n) ℝ)
    (Bineq : Matrix σ κ ℝ)
    (bineq : σ → ℝ)
    (hP_vertices : P = convexHull ℝ (Set.range vertices))
    (hP_system : P = primal_feasible_region A b)
    (hfacets : ∀ i : Fin m, facet_defining_inequality P (A i) (b i))
    (hEF : P = Prod.fst '' linear_extended_system Aeq Beq beq Aineq Bineq bineq) :
    let hvertices := vertices_feasible_of_polytope_description P A b vertices hP_vertices hP_system
    let S : Matrix.Nonnegative (Fin m) (Fin p) ℝ :=
      ⟨slack_matrix A b vertices, slack_matrix_nonneg hvertices⟩
    rank₊ S ≤ Fintype.card ρ + Fintype.card σ := by
  classical
  let hvertices := vertices_feasible_of_polytope_description P A b vertices hP_vertices hP_system
  let S : Matrix.Nonnegative (Fin m) (Fin p) ℝ :=
    ⟨slack_matrix A b vertices, slack_matrix_nonneg hvertices⟩
  let eσ : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  have hvertex_lifts :
      ∀ j : Fin p, ∃ z : κ → ℝ,
        (vertices j, z) ∈ linear_extended_system Aeq Beq beq Aineq Bineq bineq := by
    intro j
    have hjP : vertices j ∈ P := by
      rw [hP_vertices]
      exact (subset_convexHull ℝ (Set.range vertices)) (Set.mem_range_self j)
    rw [hEF] at hjP
    rcases hjP with ⟨⟨x, z⟩, hxz, hx⟩
    have hx_eq : x = vertices j := by simpa using hx
    subst hx_eq
    exact ⟨z, hxz⟩
  choose zLift hzLift using hvertex_lifts
  have hmult :
      ∀ i : Fin m, ∃ u : σ → ℝ, ∃ v : ρ → ℝ,
        0 ≤ u ∧
          u ᵥ* Aineq + v ᵥ* Aeq = A i ∧
            u ᵥ* Bineq + v ᵥ* Beq = 0 ∧
              u ⬝ᵥ bineq + v ⬝ᵥ beq = b i := by
    intro i
    exact
      exists_exact_facet_multiplier_of_extended_formulation
        P A b Aeq Beq beq Aineq Bineq bineq hfacets hEF i
  choose U V hU_nonneg hU_A hU_B hU_rhs using hmult
  let inequalitySlack : Matrix σ (Fin p) ℝ :=
    fun s j ↦ bineq s - (Aineq *ᵥ vertices j + Bineq *ᵥ zLift j) s
  have hInequalitySlack_nonneg : 0 ≤ inequalitySlack := by
    intro s j
    have hs := (mem_linear_extended_system_iff.mp (hzLift j)).2 s
    exact sub_nonneg.mpr hs
  let Fσ : Matrix (Fin m) (Fin (Fintype.card σ)) ℝ := fun i h ↦ U i (eσ.symm h)
  let Wσ : Matrix (Fin (Fintype.card σ)) (Fin p) ℝ := fun h j ↦ inequalitySlack (eσ.symm h) j
  have hFσ_nonneg : 0 ≤ Fσ := by
    intro i h
    exact hU_nonneg i (eσ.symm h)
  have hWσ_nonneg : 0 ≤ Wσ := by
    intro h j
    exact hInequalitySlack_nonneg (eσ.symm h) j
  have hFactor :
      slack_matrix A b vertices = Fσ * Wσ := by
    ext i j
    have hVeq :
        V i ⬝ᵥ beq =
          (V i ᵥ* Aeq) ⬝ᵥ vertices j + (V i ᵥ* Beq) ⬝ᵥ zLift j := by
      calc
        V i ⬝ᵥ beq = V i ⬝ᵥ (Aeq *ᵥ vertices j + Beq *ᵥ zLift j) := by
          rw [(mem_linear_extended_system_iff.mp (hzLift j)).1]
        _ = (V i ᵥ* Aeq) ⬝ᵥ vertices j + (V i ᵥ* Beq) ⬝ᵥ zLift j := by
          rw [dotProduct_add, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec]
    have hSlack_eval :
        U i ⬝ᵥ (fun s ↦ inequalitySlack s j) = slack_matrix A b vertices i j := by
      have hslack_fun :
          (fun s ↦ inequalitySlack s j) =
            bineq - fun s ↦ (Aineq *ᵥ vertices j + Bineq *ᵥ zLift j) s := by
        funext s
        simp [inequalitySlack]
      have hA_split :
          (U i ᵥ* Aineq + V i ᵥ* Aeq) ⬝ᵥ vertices j =
            (U i ᵥ* Aineq) ⬝ᵥ vertices j + (V i ᵥ* Aeq) ⬝ᵥ vertices j := by
        rw [add_dotProduct]
      have hB_split :
          (U i ᵥ* Bineq + V i ᵥ* Beq) ⬝ᵥ zLift j =
            (U i ᵥ* Bineq) ⬝ᵥ zLift j + (V i ᵥ* Beq) ⬝ᵥ zLift j := by
        rw [add_dotProduct]
      calc
        U i ⬝ᵥ (fun s ↦ inequalitySlack s j)
            = U i ⬝ᵥ bineq - U i ⬝ᵥ (fun s ↦ (Aineq *ᵥ vertices j + Bineq *ᵥ zLift j) s) := by
                rw [hslack_fun, dotProduct_sub]
        _ = U i ⬝ᵥ bineq - (U i ᵥ* Aineq) ⬝ᵥ vertices j - (U i ᵥ* Bineq) ⬝ᵥ zLift j := by
              rw [dotProduct_add, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec]
              ring
        _ = U i ⬝ᵥ bineq + V i ⬝ᵥ beq -
              ((U i ᵥ* Aineq + V i ᵥ* Aeq) ⬝ᵥ vertices j) -
              ((U i ᵥ* Bineq + V i ᵥ* Beq) ⬝ᵥ zLift j) := by
              rw [hVeq, hA_split, hB_split]
              ring
        _ = b i - (A i) ⬝ᵥ vertices j := by
              rw [hU_rhs i, hU_A i, hU_B i]
              simp
        _ = slack_matrix A b vertices i j := by
              rfl
    calc
      slack_matrix A b vertices i j = U i ⬝ᵥ (fun s ↦ inequalitySlack s j) := hSlack_eval.symm
      _ = ∑ h : Fin (Fintype.card σ), Fσ i h * Wσ h j := by
            change ∑ s : σ, U i s * inequalitySlack s j =
                ∑ h : Fin (Fintype.card σ), Fσ i h * Wσ h j
            simpa [dotProduct, Fσ, Wσ] using
              (Fintype.sum_equiv eσ
                (fun s : σ ↦ U i s * inequalitySlack s j)
                (fun h : Fin (Fintype.card σ) ↦ Fσ i h * Wσ h j)
                (fun s ↦ by simp [Fσ, Wσ]))
      _ = (Fσ * Wσ) i j := by rw [Matrix.mul_apply]
  have hfact :
      has_nonnegative_rank_factorization (S : Matrix (Fin m) (Fin p) ℝ) (Fintype.card σ) := by
    refine (has_nonnegative_rank_factorization_iff).2 ⟨Fσ, Wσ, hFσ_nonneg, hWσ_nonneg, ?_⟩
    exact hFactor
  have hstrong : rank₊ S ≤ Fintype.card σ :=
    nonnegative_rank_le_of_has_nonnegative_rank_factorization hfact
  have hσ_le : Fintype.card σ ≤ Fintype.card ρ + Fintype.card σ := by
    omega
  exact hstrong.trans hσ_le

/-- Suppose `P` is the convex hull of the given finite family and is described by the
given facet-defining inequalities. If the mixed linear system has first-coordinate
projection equal to `P`, the rectangle covering number of their slack matrix is at most
the total number of equality and inequality rows in the system. -/
theorem rectangle_covering_number_le_extended_formulation_constraint_count
    {m n p : ℕ}
    {ρ : Type u} {σ : Type v} {κ : Type w}
    [Fintype ρ] [Fintype σ] [Fintype κ]
    (P : Set (Fin n → ℝ))
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (vertices : Fin p → Fin n → ℝ)
    (Aeq : Matrix ρ (Fin n) ℝ)
    (Beq : Matrix ρ κ ℝ)
    (beq : ρ → ℝ)
    (Aineq : Matrix σ (Fin n) ℝ)
    (Bineq : Matrix σ κ ℝ)
    (bineq : σ → ℝ)
    (hP_vertices : P = convexHull ℝ (Set.range vertices))
    (hP_system : P = primal_feasible_region A b)
    (hfacets : ∀ i : Fin m, facet_defining_inequality P (A i) (b i))
    (hEF : P = Prod.fst '' linear_extended_system Aeq Beq beq Aineq Bineq bineq) :
    rectangle_covering_number (slack_matrix A b vertices) ≤ Fintype.card ρ + Fintype.card σ := by
  let hvertices :=
    vertices_feasible_of_polytope_description P A b vertices hP_vertices hP_system
  let S : Matrix.Nonnegative (Fin m) (Fin p) ℝ :=
    ⟨slack_matrix A b vertices, slack_matrix_nonneg hvertices⟩
  -- First compare the slack support invariant with the nonnegative rank of its bundled matrix.
  have hcover : rectangle_covering_number (slack_matrix A b vertices) ≤ rank₊ S := by
    simpa [S] using rectangle_covering_number_le_nonnegative_rank S
  -- The imported Yannakakis bound controls that rank by the formulation's constraint count.
  have hrank : rank₊ S ≤ Fintype.card ρ + Fintype.card σ := by
    simpa [hvertices, S] using
      nonnegative_rank_le_extended_formulation_constraint_count
        P A b vertices Aeq Beq beq Aineq Bineq bineq
          hP_vertices hP_system hfacets hEF
  exact hcover.trans hrank

/-- If `P` is given by `A x ≤ b` and the convex hull of the listed points,
a nonnegative factorization `slack_matrix A b vertices = F * W` yields the lift
`A x + F z = b`, `z ≥ 0` with visible projection exactly `P`. -/
lemma slack_factorization_lift_projection_eq
    {m n p nr : ℕ}
    (P : Set (Fin n → ℝ))
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (vertices : Fin p → Fin n → ℝ)
    (F : Matrix (Fin m) (Fin nr) ℝ)
    (W : Matrix (Fin nr) (Fin p) ℝ)
    (hF : 0 ≤ F)
    (hW : 0 ≤ W)
    (hFW : slack_matrix A b vertices = F * W)
    (hP_vertices : P = convexHull ℝ (Set.range vertices))
    (hP_system : P = primal_feasible_region A b) :
    P = Prod.fst '' linear_extended_system A F b
      (0 : Matrix (Fin nr) (Fin n) ℝ) (-1) 0 := by
  let Q :=
    Prod.fst '' linear_extended_system A F b
      (0 : Matrix (Fin nr) (Fin n) ℝ) (-1) 0
  have hQ_convex : Convex ℝ Q := by
    intro x hx y hy a b' ha hb hab
    rcases hx with ⟨⟨x, z₁⟩, hxz, rfl⟩
    rcases hy with ⟨⟨y, z₂⟩, hyz, rfl⟩
    refine ⟨(a • x + b' • y, a • z₁ + b' • z₂), ?_, rfl⟩
    rw [mem_linear_extended_system_iff] at hxz hyz ⊢
    constructor
    · ext i
      have hxEq : (A *ᵥ x) i + (F *ᵥ z₁) i = b i := by
        simpa [Pi.add_apply] using congrFun hxz.1 i
      have hyEq : (A *ᵥ y) i + (F *ᵥ z₂) i = b i := by
        simpa [Pi.add_apply] using congrFun hyz.1 i
      calc
        (A *ᵥ (a • x + b' • y) + F *ᵥ (a • z₁ + b' • z₂)) i
            = a * ((A *ᵥ x) i + (F *ᵥ z₁) i) + b' * ((A *ᵥ y) i + (F *ᵥ z₂) i) := by
                simp [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, mul_add]
                ring
        _ = a * b i + b' * b i := by rw [hxEq, hyEq]
        _ = b i := by
              calc
                a * b i + b' * b i = (a + b') * b i := by ring
                _ = b i := by rw [hab, one_mul]
    · intro h
      have hz₁_nonneg : 0 ≤ z₁ h := by
        have hh := hxz.2 h
        have hh' : -(z₁ h) ≤ 0 := by
          simpa [Matrix.neg_mulVec] using hh
        linarith
      have hz₂_nonneg : 0 ≤ z₂ h := by
        have hh := hyz.2 h
        have hh' : -(z₂ h) ≤ 0 := by
          simpa [Matrix.neg_mulVec] using hh
        linarith
      have hz_nonneg : 0 ≤ a * z₁ h + b' * z₂ h :=
        add_nonneg (mul_nonneg ha hz₁_nonneg) (mul_nonneg hb hz₂_nonneg)
      simpa [Matrix.neg_mulVec] using neg_nonpos.mpr hz_nonneg
  have hvertices_subset : Set.range vertices ⊆ Q := by
    intro x hx
    rcases hx with ⟨j, rfl⟩
    let z : Fin nr → ℝ := fun h ↦ W h j
    refine ⟨(vertices j, z), ?_, rfl⟩
    rw [mem_linear_extended_system_iff]
    constructor
    · ext i
      have hij : slack_matrix A b vertices i j = (F * W) i j := by
        simpa [hFW] using congrFun (congrFun hFW i) j
      have hmul : (F *ᵥ z) i = (F * W) i j := by
        simpa [z, Matrix.mulVec, dotProduct, Matrix.mul_apply]
      calc
        (A *ᵥ vertices j + F *ᵥ z) i = (A *ᵥ vertices j) i + (F * W) i j := by
              rw [Pi.add_apply, hmul]
        _ = b i := by
              rw [← hij, slack_matrix_apply]
              ring
    · intro h
      simpa [z, Matrix.neg_mulVec] using neg_nonpos.mpr (hW h j)
  have hP_subset : P ⊆ Q := by
    rw [hP_vertices]
    exact convexHull_min hvertices_subset hQ_convex
  ext x
  constructor
  · intro hxP
    exact hP_subset hxP
  · rintro ⟨⟨x, z⟩, hxz, rfl⟩
    rcases (mem_linear_extended_system_iff.mp hxz) with ⟨hxEq, hzLe⟩
    rw [hP_system, mem_primal_feasible_region_iff]
    intro i
    have hz_nonneg : ∀ h : Fin nr, 0 ≤ z h := by
      intro h
      have hh := hzLe h
      have hh' : -(z h) ≤ 0 := by
        simpa [Matrix.neg_mulVec] using hh
      linarith
    have hFz_nonneg : 0 ≤ (F *ᵥ z) i := by
      simpa [Matrix.mulVec, dotProduct] using
        Finset.sum_nonneg (fun h _ ↦ mul_nonneg (hF i h) (hz_nonneg h))
    have hiEq : (A *ᵥ x) i + (F *ᵥ z) i = b i := by
      simpa [Pi.add_apply] using congrFun hxEq i
    have hAx_le : (A *ᵥ x) i ≤ b i := by
      nlinarith [hiEq, hFz_nonneg]
    exact hAx_le

/-- For a nonempty set `P` presented by `A x ≤ b` and the convex hull of the
listed points, the nonnegative rank of the resulting slack matrix plus the ambient dimension
bounds both the total rows and total variables of some linear extended formulation of `P`. -/
theorem exists_extended_formulation_le_rank_add_dim
    {m n p : ℕ}
    (P : Set (Fin n → ℝ))
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (vertices : Fin p → Fin n → ℝ)
    (hP_nonempty : P.Nonempty)
    (hP_vertices : P = convexHull ℝ (Set.range vertices))
    (hP_system : P = primal_feasible_region A b) :
    let hvertices := vertices_feasible_of_polytope_description P A b vertices hP_vertices hP_system
    let S : Matrix.Nonnegative (Fin m) (Fin p) ℝ :=
      ⟨slack_matrix A b vertices, slack_matrix_nonneg hvertices⟩
    let nr := rank₊ S
    ∃ r s k : ℕ,
      ∃ hconstraints : r + s ≤ nr + n,
        ∃ hvariables : n + k ≤ nr + n,
          ∃ Aeq : Matrix (Fin r) (Fin n) ℝ,
            ∃ Beq : Matrix (Fin r) (Fin k) ℝ,
                ∃ beq : Fin r → ℝ,
                  ∃ Aineq : Matrix (Fin s) (Fin n) ℝ,
                    ∃ Bineq : Matrix (Fin s) (Fin k) ℝ,
                      ∃ bineq : Fin s → ℝ,
                      P = Prod.fst '' linear_extended_system Aeq Beq beq Aineq Bineq bineq := by
  classical
  let hvertices := vertices_feasible_of_polytope_description P A b vertices hP_vertices hP_system
  let S : Matrix.Nonnegative (Fin m) (Fin p) ℝ :=
    ⟨slack_matrix A b vertices, slack_matrix_nonneg hvertices⟩
  let nr := rank₊ S
  have hleast := nonnegative_rank_isLeast S
  rcases (has_nonnegative_rank_factorization_iff.mp hleast.1) with ⟨F, W, hF, hW, hFW⟩
  have hraw :
      P = Prod.fst '' linear_extended_system A F b
        (0 : Matrix (Fin nr) (Fin n) ℝ) (-1) 0 := by
    exact slack_factorization_lift_projection_eq P A b vertices F W hF hW hFW hP_vertices hP_system
  have hraw_nonempty :
      Set.Nonempty
        (Prod.fst '' linear_extended_system A F b
          (0 : Matrix (Fin nr) (Fin n) ℝ) (-1) 0) := by
    rw [← hraw]
    exact hP_nonempty
  rcases exists_compressed_nonnegative_lift A F b hraw_nonempty with
    ⟨r, s, k, hconstraints, hvariables, Aeq', Beq', beq', Aineq', Bineq', bineq', hcompress⟩
  refine ⟨r, s, k, ?_, ?_, Aeq', Beq', beq', Aineq', Bineq', bineq', ?_⟩
  · simpa [nr, Nat.add_comm] using hconstraints
  · simpa [nr, Nat.add_comm] using hvariables
  · exact hraw.trans hcompress

/-- If `P ⊆ ℝ^n` has a singleton or facet-slack witness of nonnegative
rank `t`, every mixed linear extended formulation of `P` has at least `t` total equality and
inequality rows. There is such a formulation with at most `t + n` total rows and at most
`t + n` total variables, including the visible coordinates. -/
theorem nonnegative_rank_bounds_extended_formulations
    {n : ℕ}
    (P : Set (Fin n → ℝ))
    (t : ℕ)
    (ht : IsNonnegativeRankOfPolytope P t) :
    (∀ {ρ : Type u} {σ : Type v} {κ : Type w} [Fintype ρ] [Fintype σ] [Fintype κ]
      (Aeq : Matrix ρ (Fin n) ℝ)
      (Beq : Matrix ρ κ ℝ)
      (beq : ρ → ℝ)
      (Aineq : Matrix σ (Fin n) ℝ)
      (Bineq : Matrix σ κ ℝ)
      (bineq : σ → ℝ),
        P = Prod.fst '' linear_extended_system Aeq Beq beq Aineq Bineq bineq →
          t ≤ Fintype.card ρ + Fintype.card σ) ∧
      ∃ r s k : ℕ,
        ∃ hconstraints : r + s ≤ t + n,
          ∃ hvariables : n + k ≤ t + n,
            ∃ Aeq : Matrix (Fin r) (Fin n) ℝ,
              ∃ Beq : Matrix (Fin r) (Fin k) ℝ,
                ∃ beq : Fin r → ℝ,
                  ∃ Aineq : Matrix (Fin s) (Fin n) ℝ,
                    ∃ Bineq : Matrix (Fin s) (Fin k) ℝ,
                      ∃ bineq : Fin s → ℝ,
                        P = Prod.fst ''
                          linear_extended_system Aeq Beq beq Aineq Bineq bineq := by
  classical
  rcases ht with ⟨x₀, hP_singleton, rfl⟩ | ⟨m, p, A, b, vertices, hP_vertices, hP_system, hfacets, ht⟩
  · constructor
    · intro ρ σ κ _ _ _ Aeq Beq beq Aineq Bineq bineq hEF
      exact Nat.zero_le _
    · -- The singleton case uses the equality-only lift `x = x₀`.
      refine ⟨n, 0, 0, by simpa, by simpa,
        (1 : Matrix (Fin n) (Fin n) ℝ), (0 : Matrix (Fin n) (Fin 0) ℝ), x₀,
        (0 : Matrix (Fin 0) (Fin n) ℝ), (0 : Matrix (Fin 0) (Fin 0) ℝ), (0 : Fin 0 → ℝ), ?_⟩
      ext x
      constructor
      · intro hx
        rw [hP_singleton] at hx
        rw [Set.mem_singleton_iff] at hx
        subst x
        refine ⟨(x₀, fun j ↦ Fin.elim0 j), ?_, rfl⟩
        rw [mem_linear_extended_system_iff]
        constructor
        · ext i
          simp
        · intro i
          exact Fin.elim0 i
      · rintro ⟨⟨x', z⟩, hxz, rfl⟩
        rw [hP_singleton, Set.mem_singleton_iff]
        have hxEq := (mem_linear_extended_system_iff.mp hxz).1
        simpa using hxEq
  · constructor
    · intro ρ σ κ _ _ _ Aeq Beq beq Aineq Bineq bineq hEF
      let hvertices := vertices_feasible_of_polytope_description P A b vertices hP_vertices hP_system
      let S : Matrix.Nonnegative (Fin m) (Fin p) ℝ :=
        ⟨slack_matrix A b vertices, slack_matrix_nonneg hvertices⟩
      have htS : rank₊ S = t := by
        simpa [hvertices, S] using ht
      simpa [htS, hvertices, S] using
        nonnegative_rank_le_extended_formulation_constraint_count
          P A b vertices Aeq Beq beq Aineq Bineq bineq hP_vertices hP_system hfacets hEF
    · have hP_nonempty : P.Nonempty := by
        by_cases hm : m = 0
        · subst hm
          refine ⟨0, ?_⟩
          rw [hP_system, mem_primal_feasible_region_iff]
          intro i
          exact Fin.elim0 i
        · let i : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
          have hface_nonempty : (face_set P (A i) (b i)).Nonempty := by
            have hproper :
                is_proper_face P (face_set P (A i) (b i)) := by
              exact
                is_facet_to_is_proper_face
                  (facet_defining_inequality_is_facet (hfacets i))
            exact (is_proper_face_iff.mp hproper).2.1
          rcases hface_nonempty with ⟨x, hxface⟩
          exact ⟨x, (mem_face_set_iff.mp hxface).1⟩
      let hvertices := vertices_feasible_of_polytope_description P A b vertices hP_vertices hP_system
      let S : Matrix.Nonnegative (Fin m) (Fin p) ℝ :=
        ⟨slack_matrix A b vertices, slack_matrix_nonneg hvertices⟩
      have htS : rank₊ S = t := by
        simpa [hvertices, S] using ht
      simpa [htS, hvertices, S] using
        exists_extended_formulation_le_rank_add_dim
          P A b vertices hP_nonempty hP_vertices hP_system
