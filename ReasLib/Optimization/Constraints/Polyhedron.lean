/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ReasLib.Analysis.Convex.Polyhedral
import Mathlib.Algebra.Order.Field.Pi
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Matrix polyhedra and feasible directions

A finite-dimensional Euclidean set is polyhedral exactly when it can be
written as `Aᵀ x ≥ b` with finitely many componentwise inequalities.
At a feasible point, the directions of norm at most one that point
weakly inward on every tight constraint form a convex set. Each such
direction preserves feasibility for all sufficiently small nonnegative
steps.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 11.
-/

@[expose] public section

noncomputable section

variable {n m : ℕ}

/-- The polyhedral feasible set `X = {x | Aᵀ x ≥ b}` written componentwise. -/
def linearlyConstrainedPolyhedron
    (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin m, b i ≤ (A.transpose.mulVec x.ofLp) i}

/-- Membership in `linearlyConstrainedPolyhedron A b` is exactly the componentwise inequality
system `Aᵀ x ≥ b`. -/
@[simp] theorem mem_linearlyConstrainedPolyhedron_iff
    (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ linearlyConstrainedPolyhedron A b ↔ ∀ i : Fin m, b i ≤ (A.transpose.mulVec x.ofLp) i :=
  Iff.rfl

/-- A Euclidean set is polyhedral exactly when it has a finite matrix presentation
`S = {x | Aᵀ x ≥ b}`, with the inequalities understood componentwise. -/
theorem Set.isPolyhedral_iff_exists_matrix (S : Set (EuclideanSpace ℝ (Fin n))) :
    S.IsPolyhedral ↔
      ∃ m : ℕ, ∃ A : Matrix (Fin n) (Fin m) ℝ, ∃ b : EuclideanSpace ℝ (Fin m),
        S = linearlyConstrainedPolyhedron A b := by
  rw [Set.isPolyhedral_iff]
  constructor
  · rintro ⟨m, a, β, rfl⟩
    refine ⟨m, fun j i ↦ -(a i j), WithLp.toLp 2 (fun i ↦ -β i), ?_⟩
    ext x
    change (∀ i, inner ℝ (a i) x ≤ β i) ↔
      (∀ i, -β i ≤ dotProduct (-(a i).ofLp) x.ofLp)
    apply forall_congr'
    intro i
    change inner ℝ (a i) x ≤ β i ↔ -β i ≤ dotProduct (-(a i).ofLp) x.ofLp
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct_comm x.ofLp (a i).ofLp, neg_dotProduct, neg_le_neg_iff]
  · rintro ⟨m, A, b, rfl⟩
    refine ⟨m, fun i ↦ WithLp.toLp 2 (fun j ↦ -A j i), fun i ↦ -b i, ?_⟩
    ext x
    rw [mem_linearlyConstrainedPolyhedron_iff, Set.mem_ofPred_eq]
    apply forall_congr'
    intro i
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change b i ≤ dotProduct (fun j ↦ A j i) x.ofLp ↔
      dotProduct x.ofLp (-(fun j ↦ A j i)) ≤ -b i
    rw [dotProduct_comm x.ofLp (-(fun j ↦ A j i)), neg_dotProduct, neg_le_neg_iff]

namespace PolyhedralDirection

/-- The active constraint indices of the polyhedron `Aᵀ x ≥ b` at the base point `x`. -/
def activeConstraints
    (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Set (Fin m) :=
  {i | (A.transpose.mulVec x.ofLp) i = b i}

/-- Membership in `activeConstraints A b x` is exactly the active-set equality
`a_iᵀ x = b_i`. -/
@[simp] theorem mem_activeConstraints_iff
    (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n))
    (i : Fin m) :
    i ∈ activeConstraints A b x ↔ (A.transpose.mulVec x.ofLp) i = b i :=
  Iff.rfl

/-- The normalized feasible-direction search set at `x`: the direction has norm at most `1` and
points weakly inward along every active constraint of `Aᵀ x ≥ b`. -/
def feasibleSet
    (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {d | ‖d‖ ≤ 1 ∧ ∀ i ∈ activeConstraints A b x, 0 ≤ (A.transpose.mulVec d.ofLp) i}

/-- Membership in `feasibleSet A b x` is exactly the unit-ball
bound together with the active-constraint linear inequalities. -/
@[simp] theorem mem_feasibleSet_iff
    (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m))
    (x d : EuclideanSpace ℝ (Fin n)) :
    d ∈ feasibleSet A b x ↔
      ‖d‖ ≤ 1 ∧ ∀ i ∈ activeConstraints A b x, 0 ≤ (A.transpose.mulVec d.ofLp) i :=
  Iff.rfl

/-- The normalized feasible-direction set is convex because the unit-ball bound and the
active-constraint inequalities are preserved under convex combinations. -/
theorem convex_feasibleSet
    (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (feasibleSet A b x) := by
  intro u hu v hv a c ha hc hac
  rcases hu with ⟨hu_norm, hu_active⟩
  rcases hv with ⟨hv_norm, hv_active⟩
  refine ⟨?_, ?_⟩
  · -- The norm bound is stable under convex combinations by the triangle inequality.
    calc
      ‖a • u + c • v‖ ≤ ‖a • u‖ + ‖c • v‖ := norm_add_le _ _
      _ = a * ‖u‖ + c * ‖v‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hc]
      _ ≤ a * 1 + c * 1 := by
        exact add_le_add (mul_le_mul_of_nonneg_left hu_norm ha)
          (mul_le_mul_of_nonneg_left hv_norm hc)
      _ = 1 := by simpa using hac
  · intro i hi
    -- The active-constraint directional inequalities are linear in the direction.
    simpa [Matrix.mulVec_add, Matrix.mulVec_smul] using
      add_nonneg (mul_nonneg ha (hu_active i hi)) (mul_nonneg hc (hv_active i hi))

/-- An inactive constraint at a feasible point has strictly positive slack. -/
private theorem inactiveSlack_pos
    (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n))
    (i : Fin m) (hx : x ∈ linearlyConstrainedPolyhedron A b)
    (hi : i ∉ activeConstraints A b x) :
    0 < (A.transpose.mulVec x.ofLp) i - b i := by
  have hx_i : b i ≤ (A.transpose.mulVec x.ofLp) i := hx i
  have hne : b i ≠ (A.transpose.mulVec x.ofLp) i := by
    intro hEq
    exact hi ((mem_activeConstraints_iff A b x i).2 hEq.symm)
  exact sub_pos.mpr (lt_of_le_of_ne hx_i hne)

/-- Each individual linear constraint stays feasible for all sufficiently small nonnegative
steps along a normalized feasible direction. -/
private theorem component_smallStep
    (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m))
    {x d : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ linearlyConstrainedPolyhedron A b)
    (hd : d ∈ feasibleSet A b x)
    (i : Fin m) :
    ∃ δ > 0, ∀ t ∈ Set.Icc (0 : ℝ) δ, b i ≤ (A.transpose.mulVec (x + t • d).ofLp) i := by
  rcases hd with ⟨_, hd_active⟩
  by_cases hi : i ∈ activeConstraints A b x
  · refine ⟨1, zero_lt_one, ?_⟩
    intro t ht
    have hactive : 0 ≤ (A.transpose.mulVec d.ofLp) i := hd_active i hi
    have hx_active : (A.transpose.mulVec x.ofLp) i = b i := (mem_activeConstraints_iff A b x i).1 hi
    have hmove :
        (A.transpose.mulVec (x + t • d).ofLp) i =
          (A.transpose.mulVec x.ofLp) i + t * (A.transpose.mulVec d.ofLp) i := by
      simp [Matrix.mulVec_add, Matrix.mulVec_smul]
    rw [hmove, hx_active]
    -- Active constraints remain feasible because their directional derivative is nonnegative.
    nlinarith [ht.1, hactive]
  · let slack : ℝ := (A.transpose.mulVec x.ofLp) i - b i
    let slope : ℝ := (A.transpose.mulVec d.ofLp) i
    let δ : ℝ := slack / (|slope| + 1)
    have hslack_pos : 0 < slack := by
      simpa [slack] using inactiveSlack_pos A b x i hx hi
    have hden_pos : 0 < |slope| + 1 := by
      positivity
    have hδ_pos : 0 < δ := by
      exact div_pos hslack_pos hden_pos
    refine ⟨δ, hδ_pos, ?_⟩
    intro t ht
    have ht_nonneg : 0 ≤ t := ht.1
    have ht_le : t ≤ δ := ht.2
    have hslope_lower : -(t * |slope|) ≤ t * slope := by
      have hmul := mul_le_mul_of_nonneg_left (neg_abs_le slope) ht_nonneg
      simpa [neg_mul, mul_comm, mul_left_comm, mul_assoc] using hmul
    have habs_bound : t * |slope| ≤ slack := by
      have hmul1 : t * |slope| ≤ t * (|slope| + 1) := by
        nlinarith [ht_nonneg, abs_nonneg slope]
      have hmul2 : t * (|slope| + 1) ≤ slack := by
        exact (le_div_iff₀ hden_pos).mp ht_le
      exact hmul1.trans hmul2
    have hslope_ge : -slack ≤ t * slope := by
      linarith
    have hmove :
        (A.transpose.mulVec (x + t • d).ofLp) i =
          (A.transpose.mulVec x.ofLp) i + t * slope := by
      simp [slope, Matrix.mulVec_add, Matrix.mulVec_smul]
    rw [hmove]
    -- Inactive constraints start with positive slack, and the step is short enough not to lose it.
    dsimp [slack] at hslope_ge ⊢
    linarith

/-- At a feasible point of `Aᵀ x ≥ b`, a normalized feasible direction admits a positive step
length whose whole closed initial segment stays in the polyhedron. -/
theorem exists_smallStep
    (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m))
    {x d : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ linearlyConstrainedPolyhedron A b)
    (hd : d ∈ feasibleSet A b x) :
    ∃ δ > 0, ∀ t ∈ Set.Icc (0 : ℝ) δ, x + t • d ∈ linearlyConstrainedPolyhedron A b := by
  classical
  choose δ hδ_pos hδ using fun i : Fin m ↦ component_smallStep A b hx hd i
  obtain ⟨ε, hε_pos, hε⟩ :=
    Pi.exists_forall_pos_add_lt (x := fun _ : Fin m ↦ (0 : ℝ)) hδ_pos
  refine ⟨ε, hε_pos, ?_⟩
  intro t ht
  rw [mem_linearlyConstrainedPolyhedron_iff]
  intro i
  have hεδ : ε < δ i := by simpa only [zero_add] using hε i
  exact hδ i t ⟨ht.1, ht.2.trans hεδ.le⟩

end PolyhedralDirection
