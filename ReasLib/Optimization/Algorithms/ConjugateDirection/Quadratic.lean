/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.QuadraticAffine
public import ReasLib.Analysis.Matrix.Symmetric
public import ReasLib.Optimization.Algorithms.ConjugateDirection
import ReasLib.Optimization.LineSearch.ProfileDeriv
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Quadratic conjugate-direction runs

Exact line searches on a positive-definite quadratic give orthogonality to the
directions already used, optimality on each affine prefix space, and finite termination.
-/

@[expose] public section

open Matrix
open scoped BigOperators

noncomputable section

namespace ConjugateDirection

/-- The affine search space `x₀ + span{d 0, ..., d i}`, based at `x₀` with direction given
by the span of the first `i + 1` search directions. -/
def searchSpace {E : Type*} [AddCommGroup E] [Module ℝ E] (x0 : E)
    (d : ℕ → E) (i : ℕ) :
    AffineSubspace ℝ E :=
  AffineSubspace.mk' x0 (Submodule.span ℝ (Set.range (fun j : Fin (i + 1) ↦ d j)))

/-- Membership in the affine search space `x₀ + span{d 0, ..., d i}` is equivalent to having
an explicit representation `x = x0 + ∑ j, β j • d j` using the first `i + 1` directions. -/
theorem mem_searchSpace_iff {E : Type*} [AddCommGroup E] [Module ℝ E] (x0 : E)
    (d : ℕ → E) (i : ℕ) (x : E) :
    x ∈ searchSpace x0 d i ↔
      ∃ β : Fin (i + 1) → ℝ, x = x0 + ∑ j : Fin (i + 1), β j • d j := by
  rw [searchSpace, AffineSubspace.mem_mk']
  constructor
  · intro hx
    rcases (Submodule.mem_span_range_iff_exists_fun (R := ℝ)).mp hx with ⟨β, hβ⟩
    refine ⟨β, ?_⟩
    -- Turn the span witness for `x - x0` back into the affine-coordinate formula for `x`.
    simpa [vsub_eq_sub, vadd_eq_add, add_assoc, add_left_comm, add_comm] using
      (congrArg (fun v : E ↦ v +ᵥ x0) hβ).symm
  · rintro ⟨β, hβ⟩
    -- Conversely, the affine-coordinate formula says exactly that `x - x0` lies in the span.
    have hx :
        x -ᵥ x0 = ∑ j : Fin (i + 1), β j • d j := by
      simpa [vsub_eq_sub, vadd_eq_add] using congrArg (fun y : E ↦ y -ᵥ x0) hβ
    exact (Submodule.mem_span_range_iff_exists_fun (R := ℝ)).mpr ⟨β, hx.symm⟩

variable {n : ℕ}

/-- A conjugate-direction run for `quadraticObjective G b c` with positive-definite
Hessian `G`, conjugacy matrix equal to `G`, and `n` active stages with exact
searches on the whole line. -/
structure IsQuadraticRun
    (G : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (A : Run n (quadraticObjective G b c)) : Prop where
  posDef : G.PosDef
  matrix_eq : A.G = G
  generated (k : ℕ) (hk : k < n) : A.ε < ‖A.g k‖
  exactLineSearch (k : ℕ) (hk : k < n) :
    IsMinOn
      (LineSearch.profile (quadraticObjective G b c) (A.x k) (A.d k))
      Set.univ
      (A.α k)

namespace IsQuadraticRun

/-- A run with positive-definite Hessian `G`, run matrix `G`, and first `n` stages
active has exact whole-line searches if each accepted gradient is orthogonal to its
search direction. -/
def of_stationary
    {G : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    {A : Run n (quadraticObjective G b c)}
    (hG : G.PosDef) (hMatrix : A.G = G)
    (hActive : ∀ k : ℕ, k < n → A.ε < ‖A.g k‖)
    (hStationary : ∀ k : ℕ, k < n → dotProduct (A.g (k + 1)) (A.d k) = 0) :
    IsQuadraticRun G b c A := by
  refine ⟨hG, hMatrix, hActive, ?_⟩
  intro k hk t _
  have hUpdate : A.x (k + 1) = A.x k + A.α k • A.d k := A.update k (hActive k hk)
  let s : EuclideanSpace ℝ (Fin n) := (t - A.α k) • A.d k
  have hPoint : A.x k + t • A.d k = A.x (k + 1) + s := by
    change A.x k + t • A.d k = A.x (k + 1) + (t - A.α k) • A.d k
    rw [hUpdate, sub_smul]
    abel
  have hLinear : dotProduct (A.g (k + 1)) s = 0 := by
    change dotProduct (A.g (k + 1)).ofLp (((t - A.α k) • A.d k).ofLp) = 0
    rw [WithLp.ofLp_smul, dotProduct_smul, hStationary k hk, smul_zero]
  have hNonneg : 0 ≤ (1 / 2 : ℝ) * dotProduct s (G.mulVec s) :=
    mul_nonneg (by norm_num) (hG.posSemidef.dotProduct_mulVec_nonneg s)
  change LineSearch.profile (quadraticObjective G b c) (A.x k) (A.d k) (A.α k) ≤
    LineSearch.profile (quadraticObjective G b c) (A.x k) (A.d k) t
  rw [LineSearch.profile_apply, LineSearch.profile_apply, ← hUpdate, hPoint,
    quadraticObjective_eq_at_reference_add_gradient_displacement G b c hG.isSymm,
    (A.hasGradientAt (k + 1)).gradient, hLinear, add_zero]
  exact le_add_of_nonneg_right hNonneg

/-- The run matrix `A.G` is positive definite because it equals the Hessian `G`. -/
theorem method_posDef
    {G : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    {A : Run n (quadraticObjective G b c)}
    (hMethod : IsQuadraticRun G b c A) :
    A.G.PosDef := by
  simpa [hMethod.matrix_eq] using hMethod.posDef

/-- The first `n` directions in a quadratic conjugate-direction method form a
`G`-conjugate family. -/
theorem conjugateFamily
    {G : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    {A : Run n (quadraticObjective G b c)}
    (hMethod : IsQuadraticRun G b c A) :
    G.IsConjugateFamily (fun i : Fin n ↦ (A.d i).ofLp) := by
  have hfamily : A.G.IsConjugateFamily (fun i : Fin n ↦ (A.d i).ofLp) :=
    A.isConjugateFamily_prefix (hG := ⟨hMethod.method_posDef⟩) fun j hj ↦
      hMethod.generated j (Nat.lt_trans (Nat.lt_succ_self j) hj)
  simpa [hMethod.matrix_eq] using hfamily

/-- A conjugate-direction run uses nonzero search directions on the first `n` stages. -/
theorem direction_ne
    {G : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    {A : Run n (quadraticObjective G b c)}
    (hMethod : IsQuadraticRun G b c A) {k : ℕ} (hk : k < n) :
    A.d k ≠ 0 := by
  simpa using hMethod.conjugateFamily.nonzero ⟨k, hk⟩

/-- A conjugate-direction run has pairwise `G`-conjugate first `n` search directions. -/
theorem conjugate
    {G : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    {A : Run n (quadraticObjective G b c)}
    (hMethod : IsQuadraticRun G b c A)
    {i j : ℕ} (hij : i < j) (hj : j < n) :
    dotProduct (A.d i) (G.mulVec (A.d j)) = 0 := by
  have hfamily :=
    Matrix.isConjugateFamily_iff.mp hMethod.conjugateFamily
  exact hfamily.2 ⟨i, Nat.lt_trans hij hj⟩ ⟨j, hj⟩ (by
    intro h
    exact Nat.ne_of_lt hij (congrArg Fin.val h))

/-- A nonterminal conjugate-direction step uses a nonzero search direction, exact line search,
and the standard iterate update. -/
theorem step
    {G : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    {A : Run n (quadraticObjective G b c)}
    (hMethod : IsQuadraticRun G b c A) {k : ℕ} (hk : k < n) :
    A.d k ≠ 0 ∧
      IsMinOn
        (LineSearch.profile (quadraticObjective G b c) (A.x k) (A.d k))
        Set.univ
        (A.α k) ∧
        A.x (k + 1) = A.x k + A.α k • A.d k := by
  refine ⟨hMethod.direction_ne hk, hMethod.exactLineSearch k hk, ?_⟩
  simpa using A.update k (hMethod.generated k hk)

/-- Along a quadratic conjugate-direction step, the next
gradient differs from the current one by the Hessian action on the accepted displacement. -/
theorem gradient_step_eq
    {G : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    {A : Run n (quadraticObjective G b c)}
    (hMethod : IsQuadraticRun G b c A) {k : ℕ} (hk : k < n) :
    A.g (k + 1) = A.g k + A.α k • Matrix.toEuclideanLin G (A.d k) := by
  have hGsymm : G.IsSymm := hMethod.posDef.isSymm
  rcases hMethod.step hk with ⟨_, _, hUpdate⟩
  have hgk : A.g k = Matrix.toEuclideanLin G (A.x k) + b := by
    -- Identify the recorded gradient with the explicit quadratic gradient at stage `k`.
    calc
      A.g k = gradient (quadraticObjective G b c) (A.x k) := by
        symm
        exact (A.hasGradientAt k).gradient
      _ = Matrix.toEuclideanLin G (A.x k) + b := gradient_quadraticObjective G b c hGsymm (A.x k)
  have hgk1 : A.g (k + 1) = Matrix.toEuclideanLin G (A.x (k + 1)) + b := by
    -- The same identification applies at the updated iterate.
    calc
      A.g (k + 1) = gradient (quadraticObjective G b c) (A.x (k + 1)) := by
        symm
        exact (A.hasGradientAt (k + 1)).gradient
      _ = Matrix.toEuclideanLin G (A.x (k + 1)) + b :=
        gradient_quadraticObjective G b c hGsymm (A.x (k + 1))
  -- Substitute the iterate update and use linearity of `Matrix.toEuclideanLin`.
  calc
    A.g (k + 1) = Matrix.toEuclideanLin G (A.x (k + 1)) + b := hgk1
    _ = Matrix.toEuclideanLin G (A.x k + A.α k • A.d k) + b := by rw [hUpdate]
    _ = Matrix.toEuclideanLin G (A.x k) + A.α k • Matrix.toEuclideanLin G (A.d k) + b := by
      simp
    _ = A.g k + A.α k • Matrix.toEuclideanLin G (A.d k) := by
      rw [hgk]
      abel

/-- The exact line search at stage `k` makes the next
gradient orthogonal to the current search direction `d k`. -/
private theorem lineSearch_gradient_orthogonal_current_direction
    {G : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    {A : Run n (quadraticObjective G b c)}
    (hMethod : IsQuadraticRun G b c A) {k : ℕ} (hk : k < n) :
    dotProduct (A.g (k + 1)) (A.d k) = 0 := by
  rcases hMethod.step hk with ⟨_, hMin, hUpdate⟩
  have hLocalMin :
      IsLocalMin (LineSearch.profile (quadraticObjective G b c) (A.x k) (A.d k)) (A.α k) := by
    -- A global minimum on `Set.univ` is, in particular, a local minimum.
    exact hMin.isLocalMin Filter.univ_mem
  have hDerivZero :
      deriv (LineSearch.profile (quadraticObjective G b c) (A.x k) (A.d k)) (A.α k) = 0 :=
    hLocalMin.deriv_eq_zero
  have hGrad :
      HasGradientAt (quadraticObjective G b c) (A.g (k + 1)) (A.x k + A.α k • A.d k) := by
    -- Rewrite the recorded next gradient onto the accepted line-search point.
    simpa [hUpdate] using A.hasGradientAt (k + 1)
  have hDeriv :
      deriv (LineSearch.profile (quadraticObjective G b c) (A.x k) (A.d k)) (A.α k) =
        dotProduct (A.g (k + 1)) (A.d k) := by
    -- The derivative of the line-search profile is the gradient pairing with the direction.
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
      hGrad.deriv_lineSearchObjective_apply
  rw [hDeriv] at hDerivZero
  exact hDerivZero

/-- The stage-`i` gradient is orthogonal to every previously used search direction. -/
theorem gradient_orthogonal_to_previous_directions
    {G : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    {A : Run n (quadraticObjective G b c)}
    (hMethod : IsQuadraticRun G b c A) :
    ∀ {i j : ℕ}, i ≤ n → j < i → dotProduct (A.g i) (A.d j) = 0
  | 0, j, _, hj => (Nat.not_lt_zero _ hj).elim
  | i + 1, j, hi, hj => by
      have hk : i < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self i) hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hj'
      · -- Exact line search gives stationarity in direction `d i`.
        simpa using lineSearch_gradient_orthogonal_current_direction hMethod hk
      · have hPrev : dotProduct (A.g i) (A.d j) = 0 :=
          gradient_orthogonal_to_previous_directions hMethod (Nat.le_of_succ_le hi) hj'
        have hConj : dotProduct (A.d j) (G.mulVec (A.d i)) = 0 :=
          hMethod.conjugate hj' hk
        -- For `j < i`, expand `g_(i+1)` using the quadratic gradient step and kill the new term
        -- by `G`-conjugacy.
        calc
          dotProduct (A.g (i + 1)) (A.d j) =
              dotProduct (A.g i + A.α i • Matrix.toEuclideanLin G (A.d i)) (A.d j) := by
                exact congrArg (fun v : EuclideanSpace ℝ (Fin n) => dotProduct v (A.d j))
                  (gradient_step_eq hMethod hk)
          _ = dotProduct (A.d j) (A.g i + A.α i • Matrix.toEuclideanLin G (A.d i)) := by
                simpa using
                  (dotProduct_comm (A.g i + A.α i • Matrix.toEuclideanLin G (A.d i)) (A.d j))
          _ = dotProduct (A.d j) (A.g i) +
                dotProduct (A.d j) (A.α i • Matrix.toEuclideanLin G (A.d i)) := by
                rw [dotProduct_add]
          _ = dotProduct (A.g i) (A.d j) +
                A.α i * dotProduct (A.d j) (G.mulVec (A.d i)) := by
                rw [dotProduct_smul, dotProduct_comm (A.d j) (A.g i)]
                simp
          _ = 0 := by simp [hPrev, hConj]

/-- If a vector lies in the span of the first `m` search
directions, then the stage-`m` gradient is orthogonal to it. -/
theorem gradient_dotProduct_eq_zero_of_mem_prefix_span
    {G : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    {A : Run n (quadraticObjective G b c)}
    (hMethod : IsQuadraticRun G b c A) {m : ℕ} (hm : m ≤ n)
    {s : EuclideanSpace ℝ (Fin n)}
    (hs : s ∈ Submodule.span ℝ (Set.range (fun j : Fin m ↦ A.d j))) :
    dotProduct (A.g m) s = 0 := by
  rcases (Submodule.mem_span_range_iff_exists_fun (R := ℝ)).mp hs with ⟨β, hβ⟩
  have hβ' : (∑ j : Fin m, β j • A.d j).ofLp = s.ofLp := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp) hβ
  have hsum : (∑ j : Fin m, β j • A.d j).ofLp = ∑ j : Fin m, β j • (A.d j).ofLp := by
    simp
  -- Expand the span element into coordinates and apply gradient orthogonality termwise.
  calc
    dotProduct (A.g m) s = (A.g m).ofLp ⬝ᵥ ∑ j : Fin m, β j • (A.d j).ofLp := by
      rw [← hβ', hsum]
    _ = ∑ j : Fin m, β j * dotProduct (A.g m) (A.d j) := by
      simp [dotProduct_sum, dotProduct_smul]
    _ = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [gradient_orthogonal_to_previous_directions hMethod hm j.is_lt]

/-- The iterate produced after stage `i` lies in the affine
search space generated by the initial point and the first `i + 1` directions. -/
theorem iterate_mem_searchSpace
    {G : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    {A : Run n (quadraticObjective G b c)}
    (hMethod : IsQuadraticRun G b c A) {i : ℕ} (hi : i < n) :
    A.x (i + 1) ∈ searchSpace A.x0 A.d i := by
  induction i with
  | zero =>
      rcases hMethod.step hi with ⟨_, _, hUpdate⟩
      rw [mem_searchSpace_iff]
      refine ⟨fun _ : Fin 1 ↦ A.α 0, ?_⟩
      -- The first accepted step is exactly `x₀ + α₀ d₀`.
      simpa [A.x_zero] using hUpdate
  | succ i ih =>
      have hPrev :
          A.x (i + 1) ∈ searchSpace A.x0 A.d i :=
        ih (Nat.lt_of_succ_lt hi)
      rcases hMethod.step hi with ⟨_, _, hUpdate⟩
      rw [mem_searchSpace_iff] at hPrev ⊢
      rcases hPrev with ⟨β, hβ⟩
      refine ⟨Fin.snoc β (A.α (i + 1)), ?_⟩
      -- Append the new step coefficient to the previously accumulated affine coordinates.
      simpa [hUpdate, hβ, Fin.sum_univ_castSucc, add_assoc] using
        (rfl : A.x0 + ∑ j : Fin (i + 2), (Fin.snoc β (A.α (i + 1)) j) • A.d j =
          A.x0 + ∑ j : Fin (i + 2), (Fin.snoc β (A.α (i + 1)) j) • A.d j)

/-- For a quadratic objective with positive-definite Hessian `G`,
the conjugate direction method has terminated by stage `n`, and the iterate `A.x n` is a global
minimizer after the first `n` exact line searches. -/
theorem terminates
    (G : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (A : Run n (quadraticObjective G b c))
    (hMethod : IsQuadraticRun G b c A) :
    A.terminatedAt n ∧ IsMinOn (quadraticObjective G b c) Set.univ (A.x n) := by
  have hGsymm : G.IsSymm := hMethod.posDef.isSymm
  have hLinInd :
      LinearIndependent ℝ (fun i : Fin n ↦ (A.d i).ofLp) := by
    exact Matrix.linearIndependent_of_isConjugateFamily hMethod.posDef hMethod.conjugateFamily
  have hSpanUnderlying :
      Submodule.span ℝ (Set.range (fun i : Fin n ↦ (A.d i).ofLp)) = ⊤ := by
    refine hLinInd.span_eq_top_of_card_eq_finrank' ?_
    simpa using (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm
  have hSpan :
      Submodule.span ℝ (Set.range (fun i : Fin n ↦ A.d i)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx' : x.ofLp ∈ Submodule.span ℝ (Set.range (fun i : Fin n ↦ (A.d i).ofLp)) := by
      rw [hSpanUnderlying]
      exact Submodule.mem_top
    rcases (Submodule.mem_span_range_iff_exists_fun (R := ℝ)).mp hx' with ⟨β, hβ⟩
    refine (Submodule.mem_span_range_iff_exists_fun (R := ℝ)).mpr ⟨β, ?_⟩
    ext i
    simpa using congrArg (fun v : Fin n → ℝ ↦ v i) hβ
  have hgn_mem :
      A.g n ∈ Submodule.span ℝ (Set.range (fun i : Fin n ↦ A.d i)) := by
    rw [hSpan]
    exact Submodule.mem_top
  have hgn_orth :
      dotProduct (A.g n) (A.g n) = 0 :=
    gradient_dotProduct_eq_zero_of_mem_prefix_span hMethod le_rfl hgn_mem
  have hgn_zero : A.g n = 0 := by
    simpa using dotProduct_self_eq_zero.mp hgn_orth
  have hTerminate : A.terminatedAt n := by
    -- Vanishing gradient implies the norm-based stopping test at stage `n`.
    rw [A.terminatedAt_iff]
    simpa [hgn_zero] using (le_of_lt A.eps_pos)
  have hGlobalMin : IsMinOn (quadraticObjective G b c) Set.univ (A.x n) := by
    -- Every displacement from `A.x n` lies in the full span of the first `n` directions.
    simp [IsMinOn]
    intro x
    change quadraticObjective G b c (A.x n) ≤ quadraticObjective G b c x
    have hs_mem :
        x - A.x n ∈ Submodule.span ℝ (Set.range (fun i : Fin n ↦ A.d i)) := by
      rw [hSpan]
      exact Submodule.mem_top
    have hs_orth :
        dotProduct (A.g n) (x - A.x n) = 0 :=
      gradient_dotProduct_eq_zero_of_mem_prefix_span hMethod le_rfl hs_mem
    have hExpand :
        quadraticObjective G b c x =
          quadraticObjective G b c (A.x n) +
            dotProduct (A.g n) (x - A.x n) +
            (1 / 2 : ℝ) * dotProduct (x - A.x n) (G.mulVec (x - A.x n)) := by
      -- Expand the quadratic objective around the terminal iterate.
      simpa [sub_eq_add_neg, add_assoc, (A.hasGradientAt n).gradient] using
        quadraticObjective_eq_at_reference_add_gradient_displacement G b c hGsymm
          (A.x n) (x - A.x n)
    have hNonneg :
        0 ≤ (1 / 2 : ℝ) * dotProduct (x - A.x n) (G.mulVec (x - A.x n)) := by
      have hQuadNonneg :
          0 ≤ dotProduct (x - A.x n) (G.mulVec (x - A.x n)) :=
        hMethod.posDef.posSemidef.dotProduct_mulVec_nonneg (x - A.x n)
      nlinarith
    -- The linear term vanishes by span orthogonality, and the quadratic remainder is nonnegative.
    rw [hExpand]
    nlinarith [hNonneg, hs_orth]
  exact ⟨hTerminate, hGlobalMin⟩

/-- For each `i < n`, the iterate `x (i + 1)` minimizes the
quadratic objective on the affine space generated by the initial point `x₀ = A.x0` and the
directions `d 0, ..., d i`. -/
theorem iterate_isMinOn_searchSpace
    (G : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (A : Run n (quadraticObjective G b c))
    (hMethod : IsQuadraticRun G b c A) {i : ℕ} (hi : i < n) :
    IsMinOn (quadraticObjective G b c) (searchSpace A.x0 A.d i) (A.x (i + 1)) := by
  have hGsymm : G.IsSymm := hMethod.posDef.isSymm
  have hIterate :
      A.x (i + 1) ∈ searchSpace A.x0 A.d i :=
    iterate_mem_searchSpace hMethod hi
  -- Compare any search-space point to the accepted iterate by its displacement in the direction
  -- span, then use the quadratic expansion and gradient orthogonality.
  simp [IsMinOn]
  intro x hx
  change quadraticObjective G b c (A.x (i + 1)) ≤ quadraticObjective G b c x
  have hs_mem :
      x - A.x (i + 1) ∈ Submodule.span ℝ (Set.range (fun j : Fin (i + 1) ↦ A.d j)) := by
    simpa [searchSpace, AffineSubspace.direction_mk'] using
      AffineSubspace.vsub_mem_direction hx hIterate
  have hs_orth :
      dotProduct (A.g (i + 1)) (x - A.x (i + 1)) = 0 :=
    gradient_dotProduct_eq_zero_of_mem_prefix_span hMethod (Nat.succ_le_of_lt hi) hs_mem
  have hExpand :
      quadraticObjective G b c x =
        quadraticObjective G b c (A.x (i + 1)) +
          dotProduct (A.g (i + 1)) (x - A.x (i + 1)) +
          (1 / 2 : ℝ) * dotProduct (x - A.x (i + 1)) (G.mulVec (x - A.x (i + 1))) := by
    -- Expand at the current iterate so the displacement lies in the known search-space span.
    simpa [sub_eq_add_neg, add_assoc, (A.hasGradientAt (i + 1)).gradient] using
      quadraticObjective_eq_at_reference_add_gradient_displacement G b c hGsymm
        (A.x (i + 1)) (x - A.x (i + 1))
  have hNonneg :
      0 ≤ (1 / 2 : ℝ) * dotProduct (x - A.x (i + 1)) (G.mulVec (x - A.x (i + 1))) := by
    have hQuadNonneg :
        0 ≤ dotProduct (x - A.x (i + 1)) (G.mulVec (x - A.x (i + 1))) :=
      hMethod.posDef.posSemidef.dotProduct_mulVec_nonneg (x - A.x (i + 1))
    nlinarith
  rw [hExpand]
  nlinarith [hNonneg, hs_orth]

end IsQuadraticRun

end ConjugateDirection
