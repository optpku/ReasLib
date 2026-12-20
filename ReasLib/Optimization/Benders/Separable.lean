/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Benders.Linear
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Benders decomposition for separable linear subproblems

Fixing the common master variable leaves one independent nonnegative
linear subproblem per block. The master uses one objective variable per
block. Representative extreme points of each dual polyhedron give
optimality cuts, and representative extreme rays of each dual cone give
feasibility cuts. Comparing objective values blockwise proves equality
of the real suprema of the original and master problems.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 8.5.
-/

public section

open scoped BigOperators Matrix

namespace Benders.Separable

variable {s n m p : ℕ}
variable {rowDim colDim : Fin s → ℕ}

/-- The feasible pairs `(x, y)` with `x ∈ X` and one nonnegative subproblem vector `y i`
satisfying `G_i y_i ≤ b_i - A_i x` in each block. -/
@[expose] def originalFeasibleSet
    (A : ∀ i : Fin s, Matrix (Fin (rowDim i)) (Fin n) ℝ)
    (G : ∀ i : Fin s, Matrix (Fin (rowDim i)) (Fin (colDim i)) ℝ)
    (b : ∀ i : Fin s, Fin (rowDim i) → ℝ)
    (X : Set (Fin n → ℝ)) :
    Set ((Fin n → ℝ) × (∀ i : Fin s, Fin (colDim i) → ℝ)) :=
  {xy |
    xy.1 ∈ X ∧
      ∀ i : Fin s,
        xy.2 i ∈ nonnegativePolyhedronLe (G i) (Benders.Affine.residual (A i) (b i) xy.1)}

/-- Membership in `originalFeasibleSet A G b X` means `x ∈ X` and each block
component `y^i` solves the ordinary Benders subproblem with right-hand side `b^i - A_i x`. -/
theorem mem_originalFeasibleSet_iff
    (A : ∀ i : Fin s, Matrix (Fin (rowDim i)) (Fin n) ℝ)
    (G : ∀ i : Fin s, Matrix (Fin (rowDim i)) (Fin (colDim i)) ℝ)
    (b : ∀ i : Fin s, Fin (rowDim i) → ℝ)
    (X : Set (Fin n → ℝ))
    (xy : (Fin n → ℝ) × (∀ i : Fin s, Fin (colDim i) → ℝ)) :
    xy ∈ originalFeasibleSet A G b X ↔
      xy.1 ∈ X ∧
        ∀ i : Fin s,
          xy.2 i ∈ nonnegativePolyhedronLe (G i) (Benders.Affine.residual (A i) (b i) xy.1) :=
  Iff.rfl

/-- Separable original feasibility means `x ∈ X` and feasibility in each single-block
Benders system with its master set taken to be `Set.univ`. -/
theorem mem_originalFeasibleSet_iff_blockwise
    (A : ∀ i : Fin s, Matrix (Fin (rowDim i)) (Fin n) ℝ)
    (G : ∀ i : Fin s, Matrix (Fin (rowDim i)) (Fin (colDim i)) ℝ)
    (b : ∀ i : Fin s, Fin (rowDim i) → ℝ)
    (X : Set (Fin n → ℝ))
    (xy : (Fin n → ℝ) × (∀ i : Fin s, Fin (colDim i) → ℝ)) :
    xy ∈ originalFeasibleSet A G b X ↔
      xy.1 ∈ X ∧
        ∀ i : Fin s,
          (xy.1, xy.2 i) ∈ Benders.Affine.originalFeasibleSet (A i) (G i) (b i) Set.univ := by
  rw [mem_originalFeasibleSet_iff]
  constructor
  · intro hxy
    refine ⟨hxy.1, ?_⟩
    intro i
    rw [Benders.Affine.mem_originalFeasibleSet_iff]
    exact ⟨Set.mem_univ _, hxy.2 i⟩
  · intro hxy
    refine ⟨hxy.1, ?_⟩
    intro i
    have hi :=
      (Benders.Affine.mem_originalFeasibleSet_iff (A i) (G i) (b i) Set.univ (xy.1, xy.2 i)).1
        (hxy.2 i)
    exact hi.2

/-- The original separable Benders value, namely the real supremum of
`c x + ∑_i h^i y^i` over the blockwise feasible pairs `(x, y)`. -/
@[expose] noncomputable def originalValue
    (A : ∀ i : Fin s, Matrix (Fin (rowDim i)) (Fin n) ℝ)
    (G : ∀ i : Fin s, Matrix (Fin (rowDim i)) (Fin (colDim i)) ℝ)
    (b : ∀ i : Fin s, Fin (rowDim i) → ℝ)
    (X : Set (Fin n → ℝ))
    (c : Fin n → ℝ)
    (h : ∀ i : Fin s, Fin (colDim i) → ℝ) : ℝ :=
  sSup
    ((fun xy : (Fin n → ℝ) × (∀ i : Fin s, Fin (colDim i) → ℝ) ↦
        c ⬝ᵥ xy.1 + ∑ i : Fin s, h i ⬝ᵥ xy.2 i) ''
      originalFeasibleSet A G b X)

/-- The master feasible pairs `(x, η)` with `x ∈ X` and one scalar `η i` per block, subject to
the optimality cuts indexed by `u i` and the feasibility cuts indexed by `r i`. -/
@[expose] def masterFeasibleSet
    (A : ∀ i : Fin s, Matrix (Fin (rowDim i)) (Fin n) ℝ)
    (b : ∀ i : Fin s, Fin (rowDim i) → ℝ)
    (X : Set (Fin n → ℝ))
    {qK qJ : Fin s → ℕ}
    (u : ∀ i : Fin s, Fin (qK i) → Fin (rowDim i) → ℝ)
    (r : ∀ i : Fin s, Fin (qJ i) → Fin (rowDim i) → ℝ) :
    Set ((Fin n → ℝ) × (Fin s → ℝ)) :=
  {xη |
    xη.1 ∈ X ∧
      (∀ i : Fin s, ∀ k : Fin (qK i), xη.2 i ≤ u i k ⬝ᵥ Benders.Affine.residual (A i) (b i) xη.1) ∧
      ∀ i : Fin s, ∀ j : Fin (qJ i), 0 ≤ r i j ⬝ᵥ Benders.Affine.residual (A i) (b i) xη.1}

/-- Membership in `masterFeasibleSet A b X u r` means satisfying the master
restriction `x ∈ X`, every blockwise optimality cut, and every blockwise feasibility cut. -/
theorem mem_masterFeasibleSet_iff
    (A : ∀ i : Fin s, Matrix (Fin (rowDim i)) (Fin n) ℝ)
    (b : ∀ i : Fin s, Fin (rowDim i) → ℝ)
    (X : Set (Fin n → ℝ))
    {qK qJ : Fin s → ℕ}
    (u : ∀ i : Fin s, Fin (qK i) → Fin (rowDim i) → ℝ)
    (r : ∀ i : Fin s, Fin (qJ i) → Fin (rowDim i) → ℝ)
    (xη : (Fin n → ℝ) × (Fin s → ℝ)) :
    xη ∈ masterFeasibleSet A b X u r ↔
      xη.1 ∈ X ∧
        (∀ i : Fin s, ∀ k : Fin (qK i),
          xη.2 i ≤ u i k ⬝ᵥ Benders.Affine.residual (A i) (b i) xη.1) ∧
        ∀ i : Fin s, ∀ j : Fin (qJ i),
          0 ≤ r i j ⬝ᵥ Benders.Affine.residual (A i) (b i) xη.1 :=
  Iff.rfl

/-- Separable master feasibility means `x ∈ X` and master feasibility in each single-block
Benders system with its master set taken to be `Set.univ`. -/
theorem mem_masterFeasibleSet_iff_blockwise
    (A : ∀ i : Fin s, Matrix (Fin (rowDim i)) (Fin n) ℝ)
    (b : ∀ i : Fin s, Fin (rowDim i) → ℝ)
    (X : Set (Fin n → ℝ))
    {qK qJ : Fin s → ℕ}
    (u : ∀ i : Fin s, Fin (qK i) → Fin (rowDim i) → ℝ)
    (r : ∀ i : Fin s, Fin (qJ i) → Fin (rowDim i) → ℝ)
    (xη : (Fin n → ℝ) × (Fin s → ℝ)) :
    xη ∈ masterFeasibleSet A b X u r ↔
      xη.1 ∈ X ∧
        ∀ i : Fin s,
          (xη.1, xη.2 i) ∈ Benders.Affine.masterFeasibleSet (A i) (b i) Set.univ (u i) (r i) := by
  rw [mem_masterFeasibleSet_iff]
  constructor
  · intro hxη
    refine ⟨hxη.1, ?_⟩
    intro i
    rw [Benders.Affine.mem_masterFeasibleSet_iff]
    exact ⟨Set.mem_univ _, hxη.2.1 i, hxη.2.2 i⟩
  · intro hxη
    refine ⟨hxη.1, ?_, ?_⟩
    · intro i k
      have hi :=
        (Benders.Affine.mem_masterFeasibleSet_iff
          (A i)
          (b i)
          Set.univ
          (u i)
          (r i)
          (xη.1, xη.2 i)).1
          (hxη.2 i)
      exact hi.2.1 k
    · intro i j
      have hi :=
        (Benders.Affine.mem_masterFeasibleSet_iff
          (A i)
          (b i)
          Set.univ
          (u i)
          (r i)
          (xη.1, xη.2 i)).1
          (hxη.2 i)
      exact hi.2.2 j

/-- The separable Benders master value, namely the real supremum of
`c x + ∑_i η_i` over the blockwise master feasible pairs `(x, η)`. -/
@[expose] noncomputable def masterValue
    (A : ∀ i : Fin s, Matrix (Fin (rowDim i)) (Fin n) ℝ)
    (b : ∀ i : Fin s, Fin (rowDim i) → ℝ)
    (X : Set (Fin n → ℝ))
    {qK qJ : Fin s → ℕ}
    (u : ∀ i : Fin s, Fin (qK i) → Fin (rowDim i) → ℝ)
    (r : ∀ i : Fin s, Fin (qJ i) → Fin (rowDim i) → ℝ)
    (c : Fin n → ℝ) : ℝ :=
  sSup
    ((fun xη : (Fin n → ℝ) × (Fin s → ℝ) ↦
        c ⬝ᵥ xη.1 + ∑ i : Fin s, xη.2 i) ''
      masterFeasibleSet A b X u r)

/-- Two sets of real numbers have the same supremum when the first is pointwise dominated
by the second and is strictly cofinal below every member of the second. -/
private lemma sSup_eq_of_mutually_cofinal
    (S T : Set ℝ)
    (hST : ∀ a ∈ S, ∃ b ∈ T, a ≤ b)
    (hTS : ∀ b ∈ T, ∀ z < b, ∃ a ∈ S, z < a) :
    sSup S = sSup T := by
  -- First dispose of the empty cases, which use the strict cofinality hypothesis asymmetrically.
  rcases S.eq_empty_or_nonempty with hS | hS
  · subst S
    have hT : T = ∅ := by
      ext b
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hb
      have hb_sub_one : b - 1 < b := by
        linarith
      obtain ⟨a, ha, _⟩ := hTS b hb (b - 1) hb_sub_one
      exact ha
    subst T
    rfl
  rcases T.eq_empty_or_nonempty with hT | hT
  · subst T
    rcases hS with ⟨a, ha⟩
    obtain ⟨b, hb, _⟩ := hST a ha
    exact hb.elim
  -- In the bounded case, compare both suprema directly with their defining order properties.
  by_cases hT_bdd : BddAbove T
  · have hS_bdd : BddAbove S := by
      rcases hT_bdd with ⟨bound, hbound⟩
      refine ⟨bound, ?_⟩
      intro a ha
      obtain ⟨b, hb, hab⟩ := hST a ha
      exact hab.trans (hbound hb)
    apply le_antisymm
    · refine csSup_le hS ?_
      intro a ha
      obtain ⟨b, hb, hab⟩ := hST a ha
      exact hab.trans (le_csSup hT_bdd hb)
    · refine csSup_le hT ?_
      intro b hb
      by_contra hnot
      have hsup_lt : sSup S < b := lt_of_not_ge hnot
      obtain ⟨a, ha, hsup_a⟩ := hTS b hb (sSup S) hsup_lt
      exact (not_lt_of_ge (le_csSup hS_bdd ha)) hsup_a
  -- If the second set is unbounded, strict cofinality forces the first to be unbounded as well.
  · have hS_not_bdd : ¬ BddAbove S := by
      intro hS_bdd
      apply hT_bdd
      rcases hS_bdd with ⟨bound, hbound⟩
      refine ⟨bound + 1, ?_⟩
      intro b hb
      by_contra hnot
      have hbound_succ : bound < bound + 1 := by
        linarith
      have hbound_lt : bound < b := lt_trans hbound_succ (lt_of_not_ge hnot)
      obtain ⟨a, ha, hbound_a⟩ := hTS b hb bound hbound_lt
      exact (not_lt_of_ge (hbound ha)) hbound_a
    rw [csSup_of_not_bddAbove hS_not_bdd, csSup_of_not_bddAbove hT_bdd]

/-- At a master point with a feasible subproblem, if `eta` satisfies all cuts from an
extreme-point representative family of the dual polyhedron, then for every positive
`epsilon` some feasible subproblem vector has objective strictly above `eta - epsilon`. -/
private lemma exists_subproblemPoint_gt_sub_of_extremePointCuts
    (A : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin p) ℝ)
    (b : Fin m → ℝ)
    (h : Fin p → ℝ)
    {qK : ℕ}
    (u : Fin qK → Fin m → ℝ)
    (hpoints : IsExtremePointRepresentativeFamily (Benders.dualPolyhedron G h) u)
    (x : Fin n → ℝ)
    (eta epsilon : ℝ)
    (hx : x ∈ Benders.Affine.projectionSet A G b)
    (hcuts : ∀ k : Fin qK, eta ≤ u k ⬝ᵥ Benders.Affine.residual A b x)
    (hepsilon : 0 < epsilon) :
    ∃ y : Fin p → ℝ,
      y ∈ nonnegativePolyhedronLe G (Benders.Affine.residual A b x) ∧
        eta - epsilon < h ⬝ᵥ y := by
  -- The cut value bounds `eta`, and the imported block theorem identifies it with the primal
  -- `EReal` supremum.
  have heta_mem : eta ∈ Benders.Affine.optimalityCutSet A b u x :=
    (Benders.Affine.mem_optimalityCutSet_iff A b u x eta).2 hcuts
  have heta_le_cut :
      (eta : EReal) ≤ Benders.Affine.optimalityCutValue A b u x :=
    le_sSup (Set.mem_image_of_mem (fun value : ℝ ↦ (value : EReal)) heta_mem)
  have heta_le_value :
      (eta : EReal) ≤ Benders.subproblemValue G h (Benders.Affine.residual A b x) := by
    rw [Benders.Affine.subproblemValue_eq_optimalityCutValue_of_extremePoints A G b h u hpoints x hx]
    exact heta_le_cut
  have hbelow_lt_value :
      ((eta - epsilon : ℝ) : EReal) <
        Benders.subproblemValue G h (Benders.Affine.residual A b x) :=
    (EReal.coe_lt_coe (sub_lt_self eta hepsilon)).trans_le heta_le_value
  -- Unpack the supremum witness; its image equation converts the `EReal` inequality back to ℝ.
  rw [Benders.subproblemValue] at hbelow_lt_value
  obtain ⟨value, ⟨y, hy, hy_value⟩, hvalue⟩ := lt_sSup_iff.mp hbelow_lt_value
  subst value
  refine ⟨y, hy, ?_⟩
  exact EReal.coe_lt_coe_iff.mp hvalue

/-- For the separable system `A_i x + G_i y_i ≤ b_i`, with `x ∈ X` and `y_i ≥ 0` in each
block, the real supremum of `c x + ∑ i, h_i y_i` equals the real supremum of `c x + ∑ i, η_i`
over the master feasible set. The optimality cuts `η_i ≤ u_ik (b_i - A_i x)` come from a
representative family of extreme points of each block dual polyhedron, and the feasibility
cuts `0 ≤ r_ij (b_i - A_i x)` come from a representative family of extreme rays of each block
dual cone. -/
theorem originalValue_eq_masterValue
    (A : ∀ i : Fin s, Matrix (Fin (rowDim i)) (Fin n) ℝ)
    (G : ∀ i : Fin s, Matrix (Fin (rowDim i)) (Fin (colDim i)) ℝ)
    (b : ∀ i : Fin s, Fin (rowDim i) → ℝ)
    (X : Set (Fin n → ℝ))
    (c : Fin n → ℝ)
    (h : ∀ i : Fin s, Fin (colDim i) → ℝ)
    {qK qJ : Fin s → ℕ}
    (u : ∀ i : Fin s, Fin (qK i) → Fin (rowDim i) → ℝ)
    (r : ∀ i : Fin s, Fin (qJ i) → Fin (rowDim i) → ℝ)
    (hpoints :
      ∀ i : Fin s,
        IsExtremePointRepresentativeFamily (Benders.dualPolyhedron (G i) (h i)) (u i))
    (hrays :
      ∀ i : Fin s,
        IsExtremeRayRepresentativeFamily (Benders.dualCone (G i)) (r i)) :
    originalValue A G b X c h =
      masterValue A b X u r c := by
  classical
  -- Compare the two real objective images through mutual cofinality rather than unfolding the
  -- imported block constructions inside the global supremum argument.
  unfold originalValue masterValue
  apply sSup_eq_of_mutually_cofinal
  · rintro value ⟨⟨x, y⟩, hxy, rfl⟩
    have hxy_data :=
      (mem_originalFeasibleSet_iff A G b X (x, y)).1 hxy
    let eta : Fin s → ℝ := fun i ↦ h i ⬝ᵥ y i
    refine ⟨c ⬝ᵥ x + ∑ i : Fin s, eta i, ?_, ?_⟩
    · refine ⟨(x, eta), ?_, rfl⟩
      rw [mem_masterFeasibleSet_iff]
      refine ⟨hxy_data.1, ?_, ?_⟩
      · intro i k
        have hu_dual : u i k ∈ Benders.dualPolyhedron (G i) (h i) :=
          (mem_extremePoints_iff_left.mp ((hpoints i).isExtremePoint k)).1
        exact Benders.subproblemObjective_le_dualObjective
          (G i) (h i) (Benders.Affine.residual (A i) (b i) x) (u i k) (y i)
          hu_dual (hxy_data.2 i)
      · intro i j
        have hx_projection : x ∈ Benders.Affine.projectionSet (A i) (G i) (b i) :=
          (Benders.Affine.mem_projectionSet_iff (A i) (G i) (b i) x).2
            ⟨y i, hxy_data.2 i⟩
        exact
          (Benders.Affine.mem_projectionSet_iff_extremeRayCuts
            (A i) (G i) (b i) (r i) (hrays i) x).1 hx_projection j
    · rfl
  · rintro value ⟨⟨x, eta⟩, hxeta, rfl⟩ z hz
    have hxeta_data :=
      (mem_masterFeasibleSet_iff A b X u r (x, eta)).1 hxeta
    let epsilon : ℝ :=
      (c ⬝ᵥ x + ∑ i : Fin s, eta i - z) / ((s : ℝ) + 1)
    have hdenominator_pos : 0 < (s : ℝ) + 1 :=
      add_pos_of_nonneg_of_pos (Nat.cast_nonneg s) zero_lt_one
    have hgap_pos : 0 < c ⬝ᵥ x + ∑ i : Fin s, eta i - z :=
      sub_pos.mpr hz
    have hepsilon : 0 < epsilon := by
      exact div_pos hgap_pos hdenominator_pos
    -- Apply the block approximation interface at the common error `epsilon` and choose all
    -- dependent witnesses simultaneously.
    have hblock :
        ∀ i : Fin s,
          ∃ yi : Fin (colDim i) → ℝ,
            yi ∈ nonnegativePolyhedronLe
              (G i) (Benders.Affine.residual (A i) (b i) x) ∧
              eta i - epsilon < h i ⬝ᵥ yi := by
      intro i
      have hx_projection : x ∈ Benders.Affine.projectionSet (A i) (G i) (b i) :=
        (Benders.Affine.mem_projectionSet_iff_extremeRayCuts
          (A i) (G i) (b i) (r i) (hrays i) x).2 (hxeta_data.2.2 i)
      exact exists_subproblemPoint_gt_sub_of_extremePointCuts
        (A i) (G i) (b i) (h i) (u i) (hpoints i) x (eta i) epsilon
        hx_projection (hxeta_data.2.1 i) hepsilon
    choose y hy_feasible hy_lower using hblock
    refine ⟨c ⬝ᵥ x + ∑ i : Fin s, h i ⬝ᵥ y i, ?_, ?_⟩
    · refine ⟨(x, y), ?_, rfl⟩
      exact (mem_originalFeasibleSet_iff A G b X (x, y)).2
        ⟨hxeta_data.1, hy_feasible⟩
    · have hsum_le :
          ∑ i : Fin s, (eta i - epsilon) ≤ ∑ i : Fin s, h i ⬝ᵥ y i := by
        exact Finset.sum_le_sum fun i _ ↦ (hy_lower i).le
      have hsum_sub :
          (∑ i : Fin s, eta i) - (s : ℝ) * epsilon ≤
            ∑ i : Fin s, h i ⬝ᵥ y i := by
        simpa [Finset.sum_sub_distrib] using hsum_le
      have hdenominator_ne : (s : ℝ) + 1 ≠ 0 := ne_of_gt hdenominator_pos
      have hepsilon_scale :
          ((s : ℝ) + 1) * epsilon =
            c ⬝ᵥ x + ∑ i : Fin s, eta i - z := by
        dsimp [epsilon]
        field_simp
      have hindex_lt : (s : ℝ) < (s : ℝ) + 1 := by
        linarith
      have herror_lt :
          (s : ℝ) * epsilon < c ⬝ᵥ x + ∑ i : Fin s, eta i - z := by
        have hscaled := mul_lt_mul_of_pos_right hindex_lt hepsilon
        rw [hepsilon_scale] at hscaled
        exact hscaled
      linarith

end Benders.Separable
