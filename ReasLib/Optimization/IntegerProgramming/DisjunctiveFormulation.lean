/-
Project credit: https://github.com/TropicalFatFish/ReasBook-integer-programming
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

public import ReasLib.Analysis.Convex.IntegralCone
public import ReasLib.Analysis.Convex.RationalPolytope
public import ReasLib.Optimization.FeasibleRegion
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith

/-!
# A mixed-integer formulation for a union of polytopes plus an integral cone

A finite union of rational polytopes added to a common finitely generated integral
cone has a rational mixed-integer linear formulation. Nonnegative integer selectors
sum to one and scale the right-hand sides of the component inequalities. The projected
point is the sum of the component vectors and a nonnegative integer combination of
the cone generators.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 4.9.3.
-/

open scoped BigOperators Matrix Pointwise

public section

/-- A nonnegative integral selector with total sum `1` has a unique
active coordinate. -/
lemma oneHotIntegralSelector
    {k : ℕ}
    (δ : Fin k → ℤ)
    (hδ_nonneg : ∀ i : Fin k, 0 ≤ δ i)
    (hδ_sum : ∑ i : Fin k, δ i = 1) :
    ∃! j : Fin k, δ j = 1 := by
  have hδ_le_one : ∀ i : Fin k, δ i ≤ 1 := by
    intro i
    let rest : ℤ := Finset.sum (Finset.univ.erase i) fun j : Fin k ↦ δ j
    have hrest_nonneg : 0 ≤ rest := by
      unfold rest
      exact Finset.sum_nonneg fun j _ ↦ hδ_nonneg j
    have hsplit : rest + δ i = 1 := by
      unfold rest
      have :
          Finset.sum (Finset.univ.erase i) (fun j : Fin k ↦ δ j) + δ i =
            ∑ j : Fin k, δ j := by
        simpa [add_comm] using
          (Finset.sum_erase_add _ _ (Finset.mem_univ i))
      rw [hδ_sum] at this
      simpa using this
    omega
  have hex : ∃ j : Fin k, δ j = 1 := by
    have h_exists_ne_zero : ∃ j : Fin k, δ j ≠ 0 := by
      by_contra hnone
      push Not at hnone
      have hsum_zero : ∑ i : Fin k, δ i = 0 := by
        simp [hnone]
      omega
    rcases h_exists_ne_zero with ⟨j, hj_ne_zero⟩
    refine ⟨j, ?_⟩
    have hzero_or_one : δ j = 0 ∨ δ j = 1 := by
      have hj_nonneg : 0 ≤ δ j := hδ_nonneg j
      have hj_le_one : δ j ≤ 1 := hδ_le_one j
      omega
    rcases hzero_or_one with hzero | hone
    · exact False.elim (hj_ne_zero hzero)
    · exact hone
  rcases hex with ⟨j, hj⟩
  refine ⟨j, hj, ?_⟩
  intro i hi
  by_contra hij
  let rest : ℤ := Finset.sum (Finset.univ.erase j) fun l : Fin k ↦ δ l
  have hsplit : rest + δ j = ∑ l : Fin k, δ l := by
    unfold rest
    simpa [add_comm] using
      (Finset.sum_erase_add _ _ (Finset.mem_univ j))
  have hrest_zero : rest = 0 := by
    rw [hδ_sum] at hsplit
    rw [hj] at hsplit
    omega
  have hi_le_rest : δ i ≤ rest := by
    unfold rest
    refine Finset.single_le_sum ?_ ?_
    · intro l _
      exact hδ_nonneg l
    · simp [hij]
  have hi_zero : δ i = 0 := by
    rw [hrest_zero] at hi_le_rest
    have hi_nonneg : 0 ≤ δ i := hδ_nonneg i
    omega
  have : False := by
    omega
  exact False.elim this

/-- A natural selector whose total mass is `1` is one-hot. -/
lemma oneHotNatSelector
    {k : ℕ}
    (δ : Fin k → ℕ)
    (hδ_sum : ∑ i : Fin k, δ i = 1) :
    ∃! j : Fin k, δ j = 1 := by
  -- Cast the natural selector into `ℤ` so the integer one-hot lemma applies unchanged.
  have hδ_nonneg : ∀ i : Fin k, (0 : ℤ) ≤ (δ i : ℤ) := by
    intro i
    exact Int.natCast_nonneg (δ i)
  have hδ_sum_int : ∑ i : Fin k, ((δ i : ℤ)) = 1 := by
    exact_mod_cast hδ_sum
  rcases oneHotIntegralSelector (fun i ↦ (δ i : ℤ)) hδ_nonneg hδ_sum_int with
    ⟨j, hj, huniq⟩
  refine ⟨j, ?_, ?_⟩
  · exact_mod_cast hj
  · intro i hi
    apply huniq
    exact_mod_cast hi

/-- For nonempty rational polytopes given by matrix inequalities, membership in their union
plus a common integral cone is equivalent to feasibility of the scaled component inequalities
with a one-hot natural selector and reconstruction from the parts and the integral rays. -/
lemma mem_union_add_intcone_iff_exists_selector
    {n k t : ℕ}
    {m : Fin k → ℕ}
    {A : ∀ i : Fin k, Matrix (Fin (m i)) (Fin n) ℚ}
    {b : ∀ i : Fin k, Fin (m i) → ℚ}
    {r : Fin t → Fin n → ℤ}
    (hPoly : ∀ i : Fin k, (rational_matrix_polyhedron (A i) (b i)).IsRationalPolytope)
    (hNonempty : ∀ i : Fin k, (rational_matrix_polyhedron (A i) (b i)).Nonempty)
    {x : Fin n → ℝ} :
    x ∈ (⋃ i : Fin k, rational_matrix_polyhedron (A i) (b i)) + integral_intcone r ↔
      ∃ xParts : Fin k → Fin n → ℝ,
        ∃ δ : Fin k → ℕ,
          ∃ μ : Fin t → ℕ,
            (∀ i : Fin k,
              (A i).map (Rat.castHom ℝ) *ᵥ xParts i ≤
                (δ i : ℝ) • (fun j : Fin (m i) ↦ (b i j : ℝ))) ∧
            x =
              (∑ i : Fin k, xParts i) +
                ∑ j : Fin t, (μ j : ℝ) • (fun l : Fin n ↦ (r j l : ℝ)) ∧
            ∑ i : Fin k, δ i = 1 := by
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    rcases Set.mem_iUnion.1 hu with ⟨i, hiu⟩
    rcases (mem_integral_intcone_iff).1 hv with ⟨a, rfl⟩
    let xParts : Fin k → Fin n → ℝ := fun j ↦ if h : j = i then u else 0
    let δ : Fin k → ℕ := fun j ↦ if j = i then 1 else 0
    refine ⟨xParts, δ, a, ?_, ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst j
        -- The active block is exactly the selected point of the chosen rational polytope.
        simpa [xParts, δ, mem_rational_matrix_polyhedron] using
          (mem_rational_matrix_polyhedron (A i) (b i) u).1 hiu
      · -- Every inactive block is the zero vector and therefore satisfies the homogeneous system.
        simp [xParts, δ, hj]
    · -- The one-hot block choice makes the lifted sum collapse back to the chosen point `u`.
      have hxParts_sum : ∑ j : Fin k, xParts j = u := by
        classical
        ext l
        rw [Finset.sum_apply, Finset.sum_eq_single i]
        · simp [xParts]
        · intro j _ hj
          simp [xParts, hj]
        · intro hi
          exact False.elim (hi (Finset.mem_univ i))
      simp [hxParts_sum]
    · -- The selector family is the characteristic function of the chosen index.
      simp [δ]
  · rintro ⟨xParts, δ, μ, hineq, hx, hδ_sum⟩
    rcases oneHotNatSelector δ hδ_sum with ⟨i, hδi, hδ_unique⟩
    have hδ_zero_of_ne : ∀ j : Fin k, j ≠ i → δ j = 0 := by
      intro j hj
      have hj_le_total : δ j ≤ ∑ l : Fin k, δ l := by
        refine Finset.single_le_sum ?_ ?_
        · intro l _
          exact Nat.zero_le (δ l)
        · exact Finset.mem_univ j
      have hj_le_one : δ j ≤ 1 := by
        simpa [hδ_sum] using hj_le_total
      have hj_ne_one : δ j ≠ 1 := by
        intro hδj
        exact hj (hδ_unique j hδj)
      omega
    have hxParts_zero_of_inactive : ∀ j : Fin k, j ≠ i → xParts j = 0 := by
      intro j hj
      have hδj_zero : δ j = 0 := hδ_zero_of_ne j hj
      have hxParts_mem_zero :
          xParts j ∈ rational_matrix_polyhedron (A j) 0 := by
        rw [mem_rational_matrix_polyhedron]
        intro i
        simpa [hδj_zero] using hineq j i
      have hzero_poly :
          rational_matrix_polyhedron (A j) 0 = ({0} : Set (Fin n → ℝ)) :=
        homogeneousMatrixPolyhedron_eq_singleton_zero_of_rationalPolytope
          (hPoly j) (hNonempty j)
      have hxParts_zero_mem : xParts j ∈ ({0} : Set (Fin n → ℝ)) := by
        simpa [hzero_poly] using hxParts_mem_zero
      simpa using hxParts_zero_mem
    have hxParts_sum :
        ∑ j : Fin k, xParts j = xParts i := by
      classical
      ext l
      rw [Fintype.sum_eq_single i]
      · intro j hj
        simp [hxParts_zero_of_inactive j hj]
    have hxPart_mem :
        xParts i ∈ rational_matrix_polyhedron (A i) (b i) := by
      rw [mem_rational_matrix_polyhedron]
      simpa [hδi] using hineq i
    have hcone_mem :
        ∑ j : Fin t, (μ j : ℝ) • (fun l : Fin n ↦ (r j l : ℝ)) ∈ integral_intcone r :=
      (mem_integral_intcone_iff).2 ⟨μ, rfl⟩
    refine Set.mem_add.2 ⟨xParts i, Set.mem_iUnion.2 ⟨i, hxPart_mem⟩,
      ∑ j : Fin t, (μ j : ℝ) • (fun l : Fin n ↦ (r j l : ℝ)), hcone_mem, ?_⟩
    -- The inactive blocks vanish, so the lifted decomposition reduces to the active polytope point.
    rw [hxParts_sum] at hx
    exact hx.symm

/-- The selector lift stores the `k` polytope-part vectors in one
auxiliary real block indexed by `Fin k × Fin n`. -/
@[expose] noncomputable def selectorConeRealAuxDim (k n : ℕ) : ℕ :=
  Fintype.card (Fin k × Fin n)

/-- Pack `k` vectors in `ℝ^n` into a single real block using the finite enumeration of
`Fin k × Fin n`. -/
@[expose] noncomputable def flattenSelectorParts
    {n k : ℕ} (xParts : Fin k → Fin n → ℝ) :
    Fin (selectorConeRealAuxDim k n) → ℝ :=
  fun a ↦
    let ij : Fin k × Fin n := (Fintype.equivFin (Fin k × Fin n)).symm a
    xParts ij.1 ij.2

/-- Recover the `k` vectors in `ℝ^n` from the packed real block using the finite enumeration
of `Fin k × Fin n`. -/
@[expose] noncomputable def unflattenSelectorParts
    {n k : ℕ} (y : Fin (selectorConeRealAuxDim k n) → ℝ) :
    Fin k → Fin n → ℝ :=
  fun i j ↦ y (Fintype.equivFin (Fin k × Fin n) (i, j))

/-- Unflattening the flattened part block recovers the original family of
polytope-part vectors. -/
theorem unflattenSelectorParts_flattenSelectorParts
    {n k : ℕ} (xParts : Fin k → Fin n → ℝ) :
    unflattenSelectorParts (flattenSelectorParts xParts) = xParts := by
  -- The finite equivalence between `Fin (card (Fin k × Fin n))` and `Fin k × Fin n` records the
  -- same coordinates in both directions.
  funext i j
  simp [unflattenSelectorParts, flattenSelectorParts]

/-- Flattening the unflattened auxiliary real block returns the original
coordinate function. -/
theorem flattenSelectorParts_unflattenSelectorParts
    {n k : ℕ} (y : Fin (selectorConeRealAuxDim k n) → ℝ) :
    flattenSelectorParts (unflattenSelectorParts y) = y := by
  -- The same coordinate equivalence reconstructs the original flattened auxiliary block.
  funext a
  exact congrArg y ((Fintype.equivFin (Fin k × Fin n)).apply_symm_apply a)

/-- Decode one flattened auxiliary selector coordinate into its
underlying `(polytope part, visible coordinate)` pair. -/
private noncomputable def selectorConeFlatIndex
    {n k : ℕ} :
    Fin (selectorConeRealAuxDim k n) → Fin k × Fin n :=
  (Fintype.equivFin (Fin k × Fin n)).symm

/-- The selector-lift rational system uses component rows, two
reconstruction row families, two selector-sum rows, and nonnegativity rows for `δ` and `μ`. -/
private inductive SelectorConeLiftRow
    {n k t : ℕ} (m : Fin k → ℕ) : Type
  | component : (i : Fin k) → Fin (m i) → SelectorConeLiftRow m
  | xEqLe : Fin n → SelectorConeLiftRow m
  | xEqGe : Fin n → SelectorConeLiftRow m
  | selectorSumLe : SelectorConeLiftRow m
  | selectorSumGe : SelectorConeLiftRow m
  | deltaNonneg : Fin k → SelectorConeLiftRow m
  | muNonneg : Fin t → SelectorConeLiftRow m
deriving Fintype, DecidableEq

/-- The selector-lift integer block contains the selector coefficients
for the component rows, the cone coefficients for the reconstruction rows, and the pure
nonnegativity/selector-sum rows. -/
private def selectorConeLiftIntCoeff
    {n k t : ℕ}
    (m : Fin k → ℕ)
    (b : ∀ i : Fin k, Fin (m i) → ℚ)
    (r : Fin t → Fin n → ℤ) :
    SelectorConeLiftRow (n := n) (t := t) m → Fin (k + t) → ℚ
  | .component i s =>
      Fin.addCases (fun i' ↦ if i' = i then -(b i s) else 0) (fun _ ↦ 0)
  | .xEqLe l =>
      Fin.addCases (fun _ ↦ 0) (fun j ↦ -(r j l : ℚ))
  | .xEqGe l =>
      Fin.addCases (fun _ ↦ 0) (fun j ↦ (r j l : ℚ))
  | .selectorSumLe =>
      Fin.addCases (fun _ ↦ 1) (fun _ ↦ 0)
  | .selectorSumGe =>
      Fin.addCases (fun _ ↦ -1) (fun _ ↦ 0)
  | .deltaNonneg i =>
      Fin.addCases (fun i' ↦ if i' = i then -1 else 0) (fun _ ↦ 0)
  | .muNonneg j =>
      Fin.addCases (fun _ ↦ 0) (fun j' ↦ if j' = j then -1 else 0)

/-- The selector-lift real block stores the visible `x`-variables and
the flattened family of auxiliary polytope-part vectors `xParts`. -/
private noncomputable def selectorConeLiftRealCoeff
    {n k t : ℕ}
    (m : Fin k → ℕ)
    (A : ∀ i : Fin k, Matrix (Fin (m i)) (Fin n) ℚ) :
    SelectorConeLiftRow (n := n) (t := t) m →
      Fin (n + selectorConeRealAuxDim k n) → ℚ
  | .component i s =>
      Fin.addCases (fun _ ↦ 0) fun a ↦
        if (selectorConeFlatIndex a).1 = i then
          A i s (selectorConeFlatIndex a).2
        else
          0
  | .xEqLe l =>
      Fin.addCases
        (fun l' ↦ if l' = l then 1 else 0)
        (fun a ↦ if (selectorConeFlatIndex a).2 = l then -1 else 0)
  | .xEqGe l =>
      Fin.addCases
        (fun l' ↦ if l' = l then -1 else 0)
        (fun a ↦ if (selectorConeFlatIndex a).2 = l then 1 else 0)
  | .selectorSumLe =>
      Fin.addCases (fun _ ↦ 0) (fun _ ↦ 0)
  | .selectorSumGe =>
      Fin.addCases (fun _ ↦ 0) (fun _ ↦ 0)
  | .deltaNonneg _ =>
      Fin.addCases (fun _ ↦ 0) (fun _ ↦ 0)
  | .muNonneg _ =>
      Fin.addCases (fun _ ↦ 0) (fun _ ↦ 0)

/-- The selector-lift right-hand side is `0` except for the selector-sum
rows encoding `∑ δᵢ = 1` as two inequalities. -/
private def selectorConeLiftRhs
    {n k t : ℕ}
    (m : Fin k → ℕ) :
    SelectorConeLiftRow (n := n) (t := t) m → ℚ
  | .selectorSumLe => 1
  | .selectorSumGe => -1
  | _ => 0

/-- Reindex the selector-lift row type by `Fin` so it can serve as the
row index of the rational mixed witness matrices. -/
private noncomputable def selectorConeWitnessRowEquiv
    {n k t : ℕ}
    (m : Fin k → ℕ) :
    SelectorConeLiftRow (n := n) (t := t) m ≃
      Fin (Fintype.card (SelectorConeLiftRow (n := n) (t := t) m)) :=
  Fintype.equivFin (SelectorConeLiftRow (n := n) (t := t) m)

/-- The integer-coefficient matrix of the selector/cone witness
polyhedron. -/
private noncomputable def selectorConeWitnessIntMatrix
    {n k t : ℕ}
    (m : Fin k → ℕ)
    (b : ∀ i : Fin k, Fin (m i) → ℚ)
    (r : Fin t → Fin n → ℤ) :
    Matrix (Fin (Fintype.card (SelectorConeLiftRow (n := n) (t := t) m))) (Fin (k + t)) ℚ := fun row j ↦
      selectorConeLiftIntCoeff m b r ((selectorConeWitnessRowEquiv m).symm row) j

/-- The real-coefficient matrix of the selector/cone witness
polyhedron. -/
private noncomputable def selectorConeWitnessRealMatrix
    {n k t : ℕ}
    (m : Fin k → ℕ)
    (A : ∀ i : Fin k, Matrix (Fin (m i)) (Fin n) ℚ) :
    Matrix (Fin (Fintype.card (SelectorConeLiftRow (n := n) (t := t) m)))
      (Fin (n + selectorConeRealAuxDim k n)) ℚ := fun row a ↦
        selectorConeLiftRealCoeff m A ((selectorConeWitnessRowEquiv m).symm row) a

/-- The right-hand side vector of the selector/cone witness
polyhedron. -/
private noncomputable def selectorConeWitnessRhs
    {n k t : ℕ}
    (m : Fin k → ℕ) :
    Fin (Fintype.card (SelectorConeLiftRow (n := n) (t := t) m)) → ℚ := fun row ↦
      selectorConeLiftRhs m ((selectorConeWitnessRowEquiv m).symm row)

/-- A singleton-weighted finite sum collapses to its active coordinate. -/
private lemma sumCastIteMul_eq_active
    {k : ℕ}
    (f : Fin k → ℝ)
    (i : Fin k)
    (c : ℚ) :
    ∑ j : Fin k, (((if j = i then c else 0 : ℚ) : ℝ) * f j) = (c : ℝ) * f i := by
  -- Only the selected coordinate survives the singleton coefficient family.
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

/-- A flattened selector-part coefficient family that only sees one
outer block recovers the corresponding component sum. -/
private lemma sumFlattenSelectorParts_eq_component
    {n k : ℕ}
    (xParts : Fin k → Fin n → ℝ)
    (i : Fin k)
    (c : Fin n → ℚ) :
    ∑ a : Fin (selectorConeRealAuxDim k n),
        (((if (selectorConeFlatIndex a).1 = i then
            c (selectorConeFlatIndex a).2 else 0 : ℚ) : ℝ) *
          flattenSelectorParts xParts a) =
      ∑ l : Fin n, (c l : ℝ) * xParts i l := by
  let e : (Fin k × Fin n) ≃ Fin (selectorConeRealAuxDim k n) := Fintype.equivFin (Fin k × Fin n)
  calc
    ∑ a : Fin (selectorConeRealAuxDim k n),
        (((if (selectorConeFlatIndex a).1 = i then
            c (selectorConeFlatIndex a).2 else 0 : ℚ) : ℝ) *
          flattenSelectorParts xParts a) =
      ∑ ij : Fin k × Fin n, (((if ij.1 = i then c ij.2 else 0 : ℚ) : ℝ) * xParts ij.1 ij.2) := by
            exact Fintype.sum_equiv e.symm
              (fun a : Fin (selectorConeRealAuxDim k n) ↦
                (((if (selectorConeFlatIndex a).1 = i then
                    c (selectorConeFlatIndex a).2 else 0 : ℚ) : ℝ) *
                  flattenSelectorParts xParts a))
              (fun ij : Fin k × Fin n ↦ (((if ij.1 = i then c ij.2 else 0 : ℚ) : ℝ) * xParts ij.1 ij.2))
              (fun a ↦ by
                rfl)
    _ = ∑ l : Fin n, (c l : ℝ) * xParts i l := by
          rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
          · simp
          · intro i' _ hi'
            simp [hi']
          · simp

/-- A flattened selector-part coefficient family that only sees one
visible coordinate sums that coordinate across all copied part blocks. -/
private lemma sumFlattenSelectorParts_eq_coordinate
    {n k : ℕ}
    (xParts : Fin k → Fin n → ℝ)
    (l : Fin n)
    (c : ℚ) :
    ∑ a : Fin (selectorConeRealAuxDim k n),
        (((if (selectorConeFlatIndex a).2 = l then c else 0 : ℚ) : ℝ) *
          flattenSelectorParts xParts a) =
      ∑ i : Fin k, (c : ℝ) * xParts i l := by
  let e : (Fin k × Fin n) ≃ Fin (selectorConeRealAuxDim k n) := Fintype.equivFin (Fin k × Fin n)
  calc
    ∑ a : Fin (selectorConeRealAuxDim k n),
        (((if (selectorConeFlatIndex a).2 = l then c else 0 : ℚ) : ℝ) *
          flattenSelectorParts xParts a) =
      ∑ ij : Fin k × Fin n, (((if ij.2 = l then c else 0 : ℚ) : ℝ) * xParts ij.1 ij.2) := by
            exact Fintype.sum_equiv e.symm
              (fun a : Fin (selectorConeRealAuxDim k n) ↦
                (((if (selectorConeFlatIndex a).2 = l then c else 0 : ℚ) : ℝ) *
                  flattenSelectorParts xParts a))
              (fun ij : Fin k × Fin n ↦ (((if ij.2 = l then c else 0 : ℚ) : ℝ) * xParts ij.1 ij.2))
              (fun a ↦ by
                rfl)
    _ = ∑ i : Fin k, (c : ℝ) * xParts i l := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl ?_
          intro i hi
          simpa using sumCastIteMul_eq_active (xParts i) l c

/-- Splitting and recombining the selector/cone integer block recovers
the original integer-coordinate vector. -/
private theorem selectorConeIntegerBlock_eta
    {k t : ℕ}
    (z : Fin (k + t) → ℝ) :
    Fin.append (fun i : Fin k ↦ z (Fin.castAdd t i)) (fun j : Fin t ↦ z (Fin.natAdd k j)) = z := by
  -- `Fin.append` is the canonical inverse to splitting the sum index by `castAdd` and `natAdd`.
  funext u
  refine Fin.addCases ?_ ?_ u
  · intro i
    simp
  · intro j
    simp

/-- Splitting the visible `x`-block and the flattened part block and then
recombining them recovers the original real-coordinate vector. -/
private theorem selectorConeRealBlock_eta
    {n k : ℕ}
    (w : Fin (n + selectorConeRealAuxDim k n) → ℝ) :
    Fin.append
        (fun i : Fin n ↦ w (Fin.castAdd (selectorConeRealAuxDim k n) i))
        (flattenSelectorParts
          (unflattenSelectorParts
            (fun a : Fin (selectorConeRealAuxDim k n) ↦ w (Fin.natAdd n a)))) = w := by
  -- The second block is just `w` reindexed through the flatten/unflatten equivalence.
  funext u
  refine Fin.addCases ?_ ?_ u
  · intro i
    simp
  · intro a
    rw [Fin.append_right, flattenSelectorParts_unflattenSelectorParts]

/-- Each scaled polytope constraint
`(A i).map (Rat.castHom ℝ) *ᵥ xParts i ≤ δ i • b i` can be rewritten as a selector-lift row with
right-hand side `0`. -/
private lemma selectorConeComponentRow_le_zero
    {n k : ℕ}
    {m : Fin k → ℕ}
    {A : ∀ i : Fin k, Matrix (Fin (m i)) (Fin n) ℚ}
    {b : ∀ i : Fin k, Fin (m i) → ℚ}
    {xParts : Fin k → Fin n → ℝ}
    {δ : Fin k → ℝ}
    (hineq : ∀ i : Fin k,
      (A i).map (Rat.castHom ℝ) *ᵥ xParts i ≤
        δ i • (fun j : Fin (m i) ↦ (b i j : ℝ)))
    (i : Fin k)
    (s : Fin (m i)) :
    ((A i).map (Rat.castHom ℝ) *ᵥ xParts i) s +
        (((-(b i s) : ℚ) : ℝ) * δ i) ≤
      0 := by
  -- Read the scaled right-hand side at coordinate `s`, then move it to the left-hand side.
  have hs : ((A i).map (Rat.castHom ℝ) *ᵥ xParts i) s ≤ δ i * (b i s : ℝ) := by
    simpa [Pi.smul_apply] using hineq i s
  have hs' :
      ((A i).map (Rat.castHom ℝ) *ᵥ xParts i) s +
          -(δ i * (b i s : ℝ)) ≤
        0 := by
    linarith
  have hrewrite :
      ((A i).map (Rat.castHom ℝ) *ᵥ xParts i) s +
          (((-(b i s) : ℚ) : ℝ) * δ i) =
        ((A i).map (Rat.castHom ℝ) *ᵥ xParts i) s +
          -(δ i * (b i s : ℝ)) := by
    calc
      ((A i).map (Rat.castHom ℝ) *ᵥ xParts i) s + (((-(b i s) : ℚ) : ℝ) * δ i)
          =
            ((A i).map (Rat.castHom ℝ) *ᵥ xParts i) s + (-((b i s : ℝ) * δ i)) := by
              simp
      _ = ((A i).map (Rat.castHom ℝ) *ᵥ xParts i) s + -(δ i * (b i s : ℝ)) := by
            rw [mul_comm]
  rw [hrewrite]
  exact hs'

/-- The reconstruction equality in the selector lift becomes a
coordinatewise equality `x l = ∑ i, xParts i l + ∑ j, μ j * r_jl`. -/
private lemma selectorConeCoordinateReconstruction
    {n k t : ℕ}
    {x : Fin n → ℝ}
    {xParts : Fin k → Fin n → ℝ}
    {μ : Fin t → ℝ}
    {r : Fin t → Fin n → ℤ}
    (hxeq :
      x = (∑ i : Fin k, xParts i) + ∑ j : Fin t, μ j • (fun l : Fin n ↦ (r j l : ℝ)))
    (l : Fin n) :
    x l = ∑ i : Fin k, xParts i l + ∑ j : Fin t, μ j * (r j l : ℝ) := by
  -- Evaluate the functional equality at coordinate `l` and unfold the scalar action.
  simpa [Pi.add_apply, Finset.sum_apply, add_comm, add_left_comm, add_assoc,
    mul_comm, mul_left_comm, mul_assoc] using congrFun hxeq l

/-- Evaluating a component selector row on the packed lift recovers the
scaled polytope inequality left-hand side. -/
private lemma selectorConePackedComponentRow_eval
    {n k t : ℕ}
    {m : Fin k → ℕ}
    {A : ∀ i : Fin k, Matrix (Fin (m i)) (Fin n) ℚ}
    {b : ∀ i : Fin k, Fin (m i) → ℚ}
    {r : Fin t → Fin n → ℤ}
    {x : Fin n → ℝ}
    {xParts : Fin k → Fin n → ℝ}
    {δ : Fin k → ℝ}
    {μ : Fin t → ℝ}
    (i : Fin k)
    (s : Fin (m i)) :
    (fun j ↦
      ((selectorConeLiftIntCoeff m b r
        (SelectorConeLiftRow.component (n := n) (t := t) i s) j : ℚ) : ℝ)) ⬝ᵥ
        (Fin.append δ μ) +
        (fun a ↦
          ((selectorConeLiftRealCoeff m A
            (SelectorConeLiftRow.component (n := n) (t := t) i s) a : ℚ) : ℝ)) ⬝ᵥ
            (Fin.append x (flattenSelectorParts xParts)) =
      ((A i).map (Rat.castHom ℝ) *ᵥ xParts i) s + (((-(b i s) : ℚ) : ℝ) * δ i) := by
  -- Split the appended blocks and collapse the singleton-supported selector coefficients.
  rw [dotProduct, dotProduct, Fin.sum_univ_add, Fin.sum_univ_add]
  simp [selectorConeLiftIntCoeff, selectorConeLiftRealCoeff]
  rw [sumCastIteMul_eq_active δ i (-(b i s)),
    sumFlattenSelectorParts_eq_component xParts i (fun l ↦ A i s l)]
  simp [Matrix.mulVec, dotProduct, add_comm, add_left_comm, add_assoc]

/-- Evaluating the `x ≤ ∑ xⁱ + ∑ μⱼ rʲ` row on the packed lift gives the
corresponding coordinate residual. -/
private lemma selectorConePackedXEqLeRow_eval
    {n k t : ℕ}
    {m : Fin k → ℕ}
    {A : ∀ i : Fin k, Matrix (Fin (m i)) (Fin n) ℚ}
    {b : ∀ i : Fin k, Fin (m i) → ℚ}
    {r : Fin t → Fin n → ℤ}
    {x : Fin n → ℝ}
    {xParts : Fin k → Fin n → ℝ}
    {δ : Fin k → ℝ}
    {μ : Fin t → ℝ}
    (l : Fin n) :
    (fun j ↦
      ((selectorConeLiftIntCoeff m b r
        (SelectorConeLiftRow.xEqLe (n := n) (t := t) l) j : ℚ) : ℝ)) ⬝ᵥ
        (Fin.append δ μ) +
    (fun a ↦
          ((selectorConeLiftRealCoeff m A
            (SelectorConeLiftRow.xEqLe (n := n) (t := t) l) a : ℚ) : ℝ)) ⬝ᵥ
            (Fin.append x (flattenSelectorParts xParts)) =
      x l - (∑ i : Fin k, xParts i l) - ∑ j : Fin t, μ j * (r j l : ℝ) := by
  -- Normalize the integer, visible-`x`, and flattened-part blocks separately before collecting
  -- them into the displayed coordinate residual.
  rw [dotProduct, dotProduct, Fin.sum_univ_add, Fin.sum_univ_add]
  simp [selectorConeLiftIntCoeff, selectorConeLiftRealCoeff]
  rw [sumCastIteMul_eq_active x l 1,
    sumFlattenSelectorParts_eq_coordinate xParts l (-1)]
  simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc, mul_comm, mul_left_comm, mul_assoc]

/-- Evaluating the `x ≥ ∑ xⁱ + ∑ μⱼ rʲ` row on the packed lift gives the
opposite coordinate residual. -/
private lemma selectorConePackedXEqGeRow_eval
    {n k t : ℕ}
    {m : Fin k → ℕ}
    {A : ∀ i : Fin k, Matrix (Fin (m i)) (Fin n) ℚ}
    {b : ∀ i : Fin k, Fin (m i) → ℚ}
    {r : Fin t → Fin n → ℤ}
    {x : Fin n → ℝ}
    {xParts : Fin k → Fin n → ℝ}
    {δ : Fin k → ℝ}
    {μ : Fin t → ℝ}
    (l : Fin n) :
    (fun j ↦
      ((selectorConeLiftIntCoeff m b r
        (SelectorConeLiftRow.xEqGe (n := n) (t := t) l) j : ℚ) : ℝ)) ⬝ᵥ
        (Fin.append δ μ) +
    (fun a ↦
          ((selectorConeLiftRealCoeff m A
            (SelectorConeLiftRow.xEqGe (n := n) (t := t) l) a : ℚ) : ℝ)) ⬝ᵥ
            (Fin.append x (flattenSelectorParts xParts)) =
      -x l + (∑ i : Fin k, xParts i l) + ∑ j : Fin t, μ j * (r j l : ℝ) := by
  -- Normalize the same three blocks as above, but keep the opposite signs coming from the
  -- `xEqGe` row coefficients.
  rw [dotProduct, dotProduct, Fin.sum_univ_add, Fin.sum_univ_add]
  simp [selectorConeLiftIntCoeff, selectorConeLiftRealCoeff]
  rw [sumCastIteMul_eq_active x l (-1),
    sumFlattenSelectorParts_eq_coordinate xParts l 1]
  simp [add_comm, add_left_comm, add_assoc, mul_comm, mul_left_comm, mul_assoc]

/-- Evaluating the selector-sum upper row on the packed lift returns the
selector total `∑ i, δ i`. -/
private lemma selectorConePackedSelectorSumLeRow_eval
    {n k t : ℕ}
    {m : Fin k → ℕ}
    {A : ∀ i : Fin k, Matrix (Fin (m i)) (Fin n) ℚ}
    {b : ∀ i : Fin k, Fin (m i) → ℚ}
    {r : Fin t → Fin n → ℤ}
    {x : Fin n → ℝ}
    {xParts : Fin k → Fin n → ℝ}
    {δ : Fin k → ℝ}
    {μ : Fin t → ℝ} :
    (fun j ↦
      ((selectorConeLiftIntCoeff m b r
        (SelectorConeLiftRow.selectorSumLe (n := n) (t := t)) j : ℚ) : ℝ)) ⬝ᵥ
        (Fin.append δ μ) +
        (fun a ↦
          ((selectorConeLiftRealCoeff m A
            (SelectorConeLiftRow.selectorSumLe (n := n) (t := t)) a : ℚ) : ℝ)) ⬝ᵥ
            (Fin.append x (flattenSelectorParts xParts)) =
      ∑ i : Fin k, δ i := by
  -- Only the selector block contributes to the selector-sum row.
  rw [dotProduct, dotProduct, Fin.sum_univ_add, Fin.sum_univ_add]
  simp [selectorConeLiftIntCoeff, selectorConeLiftRealCoeff]

/-- Evaluating the selector-sum lower row on the packed lift returns the
negated selector total `-∑ i, δ i`. -/
private lemma selectorConePackedSelectorSumGeRow_eval
    {n k t : ℕ}
    {m : Fin k → ℕ}
    {A : ∀ i : Fin k, Matrix (Fin (m i)) (Fin n) ℚ}
    {b : ∀ i : Fin k, Fin (m i) → ℚ}
    {r : Fin t → Fin n → ℤ}
    {x : Fin n → ℝ}
    {xParts : Fin k → Fin n → ℝ}
    {δ : Fin k → ℝ}
    {μ : Fin t → ℝ} :
    (fun j ↦
      ((selectorConeLiftIntCoeff m b r
        (SelectorConeLiftRow.selectorSumGe (n := n) (t := t)) j : ℚ) : ℝ)) ⬝ᵥ
        (Fin.append δ μ) +
        (fun a ↦
          ((selectorConeLiftRealCoeff m A
            (SelectorConeLiftRow.selectorSumGe (n := n) (t := t)) a : ℚ) : ℝ)) ⬝ᵥ
            (Fin.append x (flattenSelectorParts xParts)) =
      -(∑ i : Fin k, δ i) := by
  -- The lower selector-sum row differs only by an overall sign.
  rw [dotProduct, dotProduct, Fin.sum_univ_add, Fin.sum_univ_add]
  simp [selectorConeLiftIntCoeff, selectorConeLiftRealCoeff]

/-- Evaluating a selector nonnegativity row on the packed lift returns
the negated selector coordinate. -/
private lemma selectorConePackedDeltaNonnegRow_eval
    {n k t : ℕ}
    {m : Fin k → ℕ}
    {A : ∀ i : Fin k, Matrix (Fin (m i)) (Fin n) ℚ}
    {b : ∀ i : Fin k, Fin (m i) → ℚ}
    {r : Fin t → Fin n → ℤ}
    {x : Fin n → ℝ}
    {xParts : Fin k → Fin n → ℝ}
    {δ : Fin k → ℝ}
    {μ : Fin t → ℝ}
    (i : Fin k) :
    (fun j ↦
      ((selectorConeLiftIntCoeff m b r
        (SelectorConeLiftRow.deltaNonneg (n := n) (t := t) i) j : ℚ) : ℝ)) ⬝ᵥ
          (Fin.append δ μ) +
        (fun a ↦
          ((selectorConeLiftRealCoeff m A
            (SelectorConeLiftRow.deltaNonneg (n := n) (t := t) i) a : ℚ) : ℝ)) ⬝ᵥ
            (Fin.append x (flattenSelectorParts xParts)) =
      -δ i := by
  -- Only the selected `δ i` coordinate appears in this row.
  rw [dotProduct, dotProduct, Fin.sum_univ_add, Fin.sum_univ_add]
  simp [selectorConeLiftIntCoeff, selectorConeLiftRealCoeff, sumCastIteMul_eq_active]

/-- Evaluating a cone-coefficient nonnegativity row on the packed lift
returns the negated cone coordinate. -/
private lemma selectorConePackedMuNonnegRow_eval
    {n k t : ℕ}
    {m : Fin k → ℕ}
    {A : ∀ i : Fin k, Matrix (Fin (m i)) (Fin n) ℚ}
    {b : ∀ i : Fin k, Fin (m i) → ℚ}
    {r : Fin t → Fin n → ℤ}
    {x : Fin n → ℝ}
    {xParts : Fin k → Fin n → ℝ}
    {δ : Fin k → ℝ}
    {μ : Fin t → ℝ}
    (j : Fin t) :
    (fun i ↦
      ((selectorConeLiftIntCoeff m b r
        (SelectorConeLiftRow.muNonneg (n := n) (t := t) j) i : ℚ) : ℝ)) ⬝ᵥ
        (Fin.append δ μ) +
        (fun a ↦
          ((selectorConeLiftRealCoeff m A
            (SelectorConeLiftRow.muNonneg (n := n) (t := t) j) a : ℚ) : ℝ)) ⬝ᵥ
            (Fin.append x (flattenSelectorParts xParts)) =
      -μ j := by
  -- Only the selected `μ j` coordinate appears in this row.
  rw [dotProduct, dotProduct, Fin.sum_univ_add, Fin.sum_univ_add]
  simp [selectorConeLiftIntCoeff, selectorConeLiftRealCoeff, sumCastIteMul_eq_active]

/-- The selector/cone converse witness as a rational mixed polyhedron
whose integer block stores `(δ, μ)` and whose real block stores `(x, flatten xParts)`. -/
private noncomputable def selectorConeWitnessPolyhedron
    {n k t : ℕ}
    (m : Fin k → ℕ)
    (A : ∀ i : Fin k, Matrix (Fin (m i)) (Fin n) ℚ)
    (b : ∀ i : Fin k, Fin (m i) → ℚ)
    (r : Fin t → Fin n → ℤ) :
    Set (MixedRealPoint (k + t) (n + selectorConeRealAuxDim k n)) :=
  rational_mixed_polyhedron
    (selectorConeWitnessIntMatrix m b r)
    (selectorConeWitnessRealMatrix m A)
    (selectorConeWitnessRhs m)

/-- `selectorConeWitnessPolyhedron m A b r` is rational mixed polyhedral
because it is defined by the explicit selector/cone coefficient matrices. -/
private theorem selectorConeWitnessPolyhedron_isRationalMixedPolyhedron
    {n k t : ℕ}
    (m : Fin k → ℕ)
    (A : ∀ i : Fin k, Matrix (Fin (m i)) (Fin n) ℚ)
    (b : ∀ i : Fin k, Fin (m i) → ℚ)
    (r : Fin t → Fin n → ℤ) :
    is_rational_mixed_polyhedron (selectorConeWitnessPolyhedron m A b r) := by
  refine (is_rational_mixed_polyhedron_iff).2 ?_
  exact ⟨Fintype.card (SelectorConeLiftRow (n := n) (t := t) m), selectorConeWitnessIntMatrix m b r,
    selectorConeWitnessRealMatrix m A, selectorConeWitnessRhs m, rfl⟩

set_option maxHeartbeats 800000 in
/-- The canonical selector/cone witness projects to exactly the union of
the rational matrix polytope pieces translated by the common integral cone. -/
private theorem mem_selectorConeWitnessProjection_iff
    {n k t : ℕ}
    (m : Fin k → ℕ)
    (A : ∀ i : Fin k, Matrix (Fin (m i)) (Fin n) ℚ)
    (b : ∀ i : Fin k, Fin (m i) → ℚ)
    (r : Fin t → Fin n → ℤ)
    (hPoly : ∀ i : Fin k, (rational_matrix_polyhedron (A i) (b i)).IsRationalPolytope)
    (hNonempty : ∀ i : Fin k, (rational_matrix_polyhedron (A i) (b i)).Nonempty)
    {x : Fin n → ℝ} :
    x ∈ mixed_integer_x_projection (selectorConeWitnessPolyhedron m A b r) ↔
      x ∈ (⋃ i : Fin k, rational_matrix_polyhedron (A i) (b i)) + integral_intcone r := by
  classical
  let rowEquiv :
      SelectorConeLiftRow (n := n) (t := t) m ≃
        Fin (Fintype.card (SelectorConeLiftRow (n := n) (t := t) m)) :=
    selectorConeWitnessRowEquiv m
  let intMatrix :
      Matrix (Fin (Fintype.card (SelectorConeLiftRow (n := n) (t := t) m)))
        (Fin (k + t)) ℚ := Matrix.of fun row j ↦
          selectorConeLiftIntCoeff m b r (rowEquiv.symm row) j
  let realMatrix :
      Matrix (Fin (Fintype.card (SelectorConeLiftRow (n := n) (t := t) m)))
        (Fin (n + selectorConeRealAuxDim k n)) ℚ := Matrix.of fun row a ↦
          selectorConeLiftRealCoeff m A (rowEquiv.symm row) a
  let rhs :
      Fin (Fintype.card (SelectorConeLiftRow (n := n) (t := t) m)) → ℚ := fun row ↦
        selectorConeLiftRhs m (rowEquiv.symm row)
  rw [mem_mixed_integer_x_projection_iff]
  constructor
  · rintro ⟨y, z, hzWitness⟩
    have hz :
        ((intMatrix.map (Rat.castHom ℝ)) *ᵥ (fun j : Fin (k + t) ↦ (z j : ℝ)) +
            (realMatrix.map (Rat.castHom ℝ)) *ᵥ Fin.append x y) ≤
          fun row ↦ (rhs row : ℝ) := by
      rw [selectorConeWitnessPolyhedron, mem_rational_mixed_polyhedron_iff] at hzWitness
      exact hzWitness
    let xParts : Fin k → Fin n → ℝ := unflattenSelectorParts y
    let δInt : Fin k → ℤ := fun i ↦ z (Fin.castAdd t i)
    let μInt : Fin t → ℤ := fun j ↦ z (Fin.natAdd k j)
    have hIntEta :
        Fin.append (fun i : Fin k ↦ (δInt i : ℝ)) (fun j : Fin t ↦ (μInt j : ℝ)) =
          fun j : Fin (k + t) ↦ (z j : ℝ) := by
      funext j
      refine Fin.addCases ?_ ?_ j
      · intro i
        simp [δInt]
      · intro j
        simp [μInt]
    have hRealEta :
        Fin.append x (flattenSelectorParts xParts) = Fin.append x y := by
      simp [xParts, flattenSelectorParts_unflattenSelectorParts]
    have hComponentEval :
        ∀ (i : Fin k) (s : Fin (m i)),
          (((intMatrix.map (Rat.castHom ℝ)) *ᵥ (fun j : Fin (k + t) ↦ (z j : ℝ))) +
              ((realMatrix.map (Rat.castHom ℝ)) *ᵥ Fin.append x y))
              (rowEquiv (SelectorConeLiftRow.component (n := n) (t := t) i s)) =
            ((A i).map (Rat.castHom ℝ) *ᵥ xParts i) s + (((-(b i s) : ℚ) : ℝ) * (δInt i : ℝ)) := by
      intro i s
      simpa [intMatrix, realMatrix, Matrix.map_apply, Matrix.of_apply, rowEquiv, Matrix.mulVec, dotProduct, hIntEta, hRealEta,
        add_comm, add_left_comm, add_assoc] using
        (selectorConePackedComponentRow_eval (A := A) (b := b) (r := r) (x := x)
          (xParts := xParts) (δ := fun i ↦ (δInt i : ℝ)) (μ := fun j ↦ (μInt j : ℝ)) i s)
    have hXEqLeEval :
        ∀ l : Fin n,
          (((intMatrix.map (Rat.castHom ℝ)) *ᵥ (fun j : Fin (k + t) ↦ (z j : ℝ))) +
              ((realMatrix.map (Rat.castHom ℝ)) *ᵥ Fin.append x y))
              (rowEquiv (SelectorConeLiftRow.xEqLe (n := n) (t := t) l)) =
            x l - (∑ i : Fin k, xParts i l) - ∑ j : Fin t, (μInt j : ℝ) * (r j l : ℝ) := by
      intro l
      simpa [intMatrix, realMatrix, Matrix.map_apply, Matrix.of_apply, rowEquiv, Matrix.mulVec, dotProduct, hIntEta, hRealEta,
        add_comm, add_left_comm, add_assoc] using
        (selectorConePackedXEqLeRow_eval (A := A) (b := b) (r := r) (x := x)
          (xParts := xParts) (δ := fun i ↦ (δInt i : ℝ)) (μ := fun j ↦ (μInt j : ℝ)) l)
    have hXEqGeEval :
        ∀ l : Fin n,
          (((intMatrix.map (Rat.castHom ℝ)) *ᵥ (fun j : Fin (k + t) ↦ (z j : ℝ))) +
              ((realMatrix.map (Rat.castHom ℝ)) *ᵥ Fin.append x y))
              (rowEquiv (SelectorConeLiftRow.xEqGe (n := n) (t := t) l)) =
            -x l + (∑ i : Fin k, xParts i l) + ∑ j : Fin t, (μInt j : ℝ) * (r j l : ℝ) := by
      intro l
      simpa [intMatrix, realMatrix, Matrix.map_apply, Matrix.of_apply, rowEquiv, Matrix.mulVec, dotProduct, hIntEta, hRealEta,
        add_comm, add_left_comm, add_assoc] using
        (selectorConePackedXEqGeRow_eval (A := A) (b := b) (r := r) (x := x)
          (xParts := xParts) (δ := fun i ↦ (δInt i : ℝ)) (μ := fun j ↦ (μInt j : ℝ)) l)
    have hSelectorSumLeEval :
        (((intMatrix.map (Rat.castHom ℝ)) *ᵥ (fun j : Fin (k + t) ↦ (z j : ℝ))) +
            ((realMatrix.map (Rat.castHom ℝ)) *ᵥ Fin.append x y))
            (rowEquiv (SelectorConeLiftRow.selectorSumLe (n := n) (t := t))) =
          ∑ i : Fin k, (δInt i : ℝ) := by
      simpa [intMatrix, realMatrix, Matrix.map_apply, Matrix.of_apply, rowEquiv, Matrix.mulVec, dotProduct, hIntEta, hRealEta,
        add_comm, add_left_comm, add_assoc] using
        (selectorConePackedSelectorSumLeRow_eval (A := A) (b := b) (r := r) (x := x)
          (xParts := xParts) (δ := fun i ↦ (δInt i : ℝ)) (μ := fun j ↦ (μInt j : ℝ)))
    have hSelectorSumGeEval :
        (((intMatrix.map (Rat.castHom ℝ)) *ᵥ (fun j : Fin (k + t) ↦ (z j : ℝ))) +
            ((realMatrix.map (Rat.castHom ℝ)) *ᵥ Fin.append x y))
            (rowEquiv (SelectorConeLiftRow.selectorSumGe (n := n) (t := t))) =
          -(∑ i : Fin k, (δInt i : ℝ)) := by
      simpa [intMatrix, realMatrix, Matrix.map_apply, Matrix.of_apply, rowEquiv, Matrix.mulVec, dotProduct, hIntEta, hRealEta,
        add_comm, add_left_comm, add_assoc] using
        (selectorConePackedSelectorSumGeRow_eval (A := A) (b := b) (r := r) (x := x)
          (xParts := xParts) (δ := fun i ↦ (δInt i : ℝ)) (μ := fun j ↦ (μInt j : ℝ)))
    have hDeltaNonnegEval :
        ∀ i : Fin k,
          (((intMatrix.map (Rat.castHom ℝ)) *ᵥ (fun j : Fin (k + t) ↦ (z j : ℝ))) +
              ((realMatrix.map (Rat.castHom ℝ)) *ᵥ Fin.append x y))
              (rowEquiv (SelectorConeLiftRow.deltaNonneg (n := n) (t := t) i)) =
            -((δInt i : ℝ)) := by
      intro i
      simpa [intMatrix, realMatrix, Matrix.map_apply, Matrix.of_apply, rowEquiv, Matrix.mulVec, dotProduct, hIntEta, hRealEta,
        add_comm, add_left_comm, add_assoc] using
        (selectorConePackedDeltaNonnegRow_eval (A := A) (b := b) (r := r) (x := x)
          (xParts := xParts) (δ := fun i ↦ (δInt i : ℝ)) (μ := fun j ↦ (μInt j : ℝ)) i)
    have hMuNonnegEval :
        ∀ j : Fin t,
          (((intMatrix.map (Rat.castHom ℝ)) *ᵥ (fun j' : Fin (k + t) ↦ (z j' : ℝ))) +
              ((realMatrix.map (Rat.castHom ℝ)) *ᵥ Fin.append x y))
              (rowEquiv (SelectorConeLiftRow.muNonneg (n := n) (t := t) j)) =
            -((μInt j : ℝ)) := by
      intro j
      simpa [intMatrix, realMatrix, Matrix.map_apply, Matrix.of_apply, rowEquiv, Matrix.mulVec, dotProduct, hIntEta, hRealEta,
        add_comm, add_left_comm, add_assoc] using
        (selectorConePackedMuNonnegRow_eval (A := A) (b := b) (r := r) (x := x)
          (xParts := xParts) (δ := fun i ↦ (δInt i : ℝ)) (μ := fun j ↦ (μInt j : ℝ)) j)
    have hineq :
        ∀ i : Fin k,
          (A i).map (Rat.castHom ℝ) *ᵥ xParts i ≤
            (δInt i : ℝ) • (fun j : Fin (m i) ↦ (b i j : ℝ)) := by
      intro i s
      have hrow :
          (((intMatrix.map (Rat.castHom ℝ)) *ᵥ (fun j : Fin (k + t) ↦ (z j : ℝ))) +
              ((realMatrix.map (Rat.castHom ℝ)) *ᵥ Fin.append x y))
              (rowEquiv (SelectorConeLiftRow.component (n := n) (t := t) i s)) ≤
            (rhs (rowEquiv (SelectorConeLiftRow.component (n := n) (t := t) i s)) : ℝ) :=
        hz (rowEquiv (SelectorConeLiftRow.component (n := n) (t := t) i s))
      have hrowZero :
          ((A i).map (Rat.castHom ℝ) *ᵥ xParts i) s + (((-(b i s) : ℚ) : ℝ) * (δInt i : ℝ)) ≤ 0 := by
        calc
          ((A i).map (Rat.castHom ℝ) *ᵥ xParts i) s + (((-(b i s) : ℚ) : ℝ) * (δInt i : ℝ))
              =
            (((intMatrix.map (Rat.castHom ℝ)) *ᵥ (fun j : Fin (k + t) ↦ (z j : ℝ))) +
                ((realMatrix.map (Rat.castHom ℝ)) *ᵥ Fin.append x y))
                (rowEquiv (SelectorConeLiftRow.component (n := n) (t := t) i s)) := (hComponentEval i s).symm
          _ ≤ (rhs (rowEquiv (SelectorConeLiftRow.component (n := n) (t := t) i s)) : ℝ) := hrow
          _ = 0 := by simp [rhs, rowEquiv, selectorConeLiftRhs]
      have hrowZero' :
          ((A i).map (Rat.castHom ℝ) *ᵥ xParts i) s - (δInt i : ℝ) * (b i s : ℝ) ≤ 0 := by
        simpa [sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc] using hrowZero
      have hs :
          ((A i).map (Rat.castHom ℝ) *ᵥ xParts i) s ≤ (δInt i : ℝ) * (b i s : ℝ) := by
        linarith [hrowZero']
      simpa [Pi.smul_apply] using hs
    have hxeq :
        x =
          (∑ i : Fin k, xParts i) +
            ∑ j : Fin t, (μInt j : ℝ) • (fun l : Fin n ↦ (r j l : ℝ)) := by
      ext l
      have hrowLe :
          (((intMatrix.map (Rat.castHom ℝ)) *ᵥ (fun j : Fin (k + t) ↦ (z j : ℝ))) +
              ((realMatrix.map (Rat.castHom ℝ)) *ᵥ Fin.append x y))
              (rowEquiv (SelectorConeLiftRow.xEqLe (n := n) (t := t) l)) ≤
            (rhs (rowEquiv (SelectorConeLiftRow.xEqLe (n := n) (t := t) l)) : ℝ) :=
        hz (rowEquiv (SelectorConeLiftRow.xEqLe (n := n) (t := t) l))
      have hrowGe :
          (((intMatrix.map (Rat.castHom ℝ)) *ᵥ (fun j : Fin (k + t) ↦ (z j : ℝ))) +
              ((realMatrix.map (Rat.castHom ℝ)) *ᵥ Fin.append x y))
              (rowEquiv (SelectorConeLiftRow.xEqGe (n := n) (t := t) l)) ≤
            (rhs (rowEquiv (SelectorConeLiftRow.xEqGe (n := n) (t := t) l)) : ℝ) :=
        hz (rowEquiv (SelectorConeLiftRow.xEqGe (n := n) (t := t) l))
      have hle :
          x l - (∑ i : Fin k, xParts i l) - ∑ j : Fin t, (μInt j : ℝ) * (r j l : ℝ) ≤ 0 := by
        calc
          x l - (∑ i : Fin k, xParts i l) - ∑ j : Fin t, (μInt j : ℝ) * (r j l : ℝ)
              =
            (((intMatrix.map (Rat.castHom ℝ)) *ᵥ (fun j : Fin (k + t) ↦ (z j : ℝ))) +
                ((realMatrix.map (Rat.castHom ℝ)) *ᵥ Fin.append x y))
                (rowEquiv (SelectorConeLiftRow.xEqLe (n := n) (t := t) l)) := (hXEqLeEval l).symm
          _ ≤ (rhs (rowEquiv (SelectorConeLiftRow.xEqLe (n := n) (t := t) l)) : ℝ) := hrowLe
          _ = 0 := by simp [rhs, rowEquiv, selectorConeLiftRhs]
      have hge :
          -x l + (∑ i : Fin k, xParts i l) + ∑ j : Fin t, (μInt j : ℝ) * (r j l : ℝ) ≤ 0 := by
        calc
          -x l + (∑ i : Fin k, xParts i l) + ∑ j : Fin t, (μInt j : ℝ) * (r j l : ℝ)
              =
            (((intMatrix.map (Rat.castHom ℝ)) *ᵥ (fun j : Fin (k + t) ↦ (z j : ℝ))) +
                ((realMatrix.map (Rat.castHom ℝ)) *ᵥ Fin.append x y))
                (rowEquiv (SelectorConeLiftRow.xEqGe (n := n) (t := t) l)) := (hXEqGeEval l).symm
          _ ≤ (rhs (rowEquiv (SelectorConeLiftRow.xEqGe (n := n) (t := t) l)) : ℝ) := hrowGe
          _ = 0 := by simp [rhs, rowEquiv, selectorConeLiftRhs]
      have hx_le : x l ≤ ∑ i : Fin k, xParts i l + ∑ j : Fin t, (μInt j : ℝ) * (r j l : ℝ) := by
        linarith [hle]
      have hx_ge : ∑ i : Fin k, xParts i l + ∑ j : Fin t, (μInt j : ℝ) * (r j l : ℝ) ≤ x l := by
        linarith [hge]
      simpa [Pi.add_apply, Finset.sum_apply, add_comm, add_left_comm, add_assoc,
        mul_comm, mul_left_comm, mul_assoc] using le_antisymm hx_le hx_ge
    have hδsum : ∑ i : Fin k, (δInt i : ℝ) = 1 := by
      let rowSelLe := rowEquiv (SelectorConeLiftRow.selectorSumLe (n := n) (t := t))
      let rowSelGe := rowEquiv (SelectorConeLiftRow.selectorSumGe (n := n) (t := t))
      have hrowLe :
          (((intMatrix.map (Rat.castHom ℝ)) *ᵥ (fun j : Fin (k + t) ↦ (z j : ℝ))) +
              ((realMatrix.map (Rat.castHom ℝ)) *ᵥ Fin.append x y))
              rowSelLe ≤
            (rhs rowSelLe : ℝ) := hz rowSelLe
      have hrowGe :
          (((intMatrix.map (Rat.castHom ℝ)) *ᵥ (fun j : Fin (k + t) ↦ (z j : ℝ))) +
              ((realMatrix.map (Rat.castHom ℝ)) *ᵥ Fin.append x y))
              rowSelGe ≤
            (rhs rowSelGe : ℝ) := hz rowSelGe
      have hle : ∑ i : Fin k, (δInt i : ℝ) ≤ 1 := by
        calc
          ∑ i : Fin k, (δInt i : ℝ) =
            (((intMatrix.map (Rat.castHom ℝ)) *ᵥ (fun j : Fin (k + t) ↦ (z j : ℝ))) +
                ((realMatrix.map (Rat.castHom ℝ)) *ᵥ Fin.append x y)) rowSelLe :=
              hSelectorSumLeEval.symm
          _ ≤ (rhs rowSelLe : ℝ) := hrowLe
          _ = 1 := by simp [rowSelLe, rhs, rowEquiv, selectorConeLiftRhs]
      have hge : -(∑ i : Fin k, (δInt i : ℝ)) ≤ -1 := by
        calc
          -(∑ i : Fin k, (δInt i : ℝ)) =
            (((intMatrix.map (Rat.castHom ℝ)) *ᵥ (fun j : Fin (k + t) ↦ (z j : ℝ))) +
                ((realMatrix.map (Rat.castHom ℝ)) *ᵥ Fin.append x y)) rowSelGe :=
              hSelectorSumGeEval.symm
          _ ≤ (rhs rowSelGe : ℝ) := hrowGe
          _ = -1 := by simp [rowSelGe, rhs, rowEquiv, selectorConeLiftRhs]
      linarith
    have hδnonneg : ∀ i : Fin k, 0 ≤ (δInt i : ℝ) := by
      intro i
      have hrow :
          (((intMatrix.map (Rat.castHom ℝ)) *ᵥ (fun j : Fin (k + t) ↦ (z j : ℝ))) +
              ((realMatrix.map (Rat.castHom ℝ)) *ᵥ Fin.append x y))
              (rowEquiv (SelectorConeLiftRow.deltaNonneg (n := n) (t := t) i)) ≤
            (rhs (rowEquiv (SelectorConeLiftRow.deltaNonneg (n := n) (t := t) i)) : ℝ) :=
        hz (rowEquiv (SelectorConeLiftRow.deltaNonneg (n := n) (t := t) i))
      have hnonneg : -((δInt i : ℝ)) ≤ 0 := by
        calc
          -((δInt i : ℝ)) =
            (((intMatrix.map (Rat.castHom ℝ)) *ᵥ (fun j : Fin (k + t) ↦ (z j : ℝ))) +
                ((realMatrix.map (Rat.castHom ℝ)) *ᵥ Fin.append x y))
                (rowEquiv (SelectorConeLiftRow.deltaNonneg (n := n) (t := t) i)) := (hDeltaNonnegEval i).symm
          _ ≤ (rhs (rowEquiv (SelectorConeLiftRow.deltaNonneg (n := n) (t := t) i)) : ℝ) := hrow
          _ = 0 := by simp [rhs, rowEquiv, selectorConeLiftRhs]
      linarith
    have hμnonneg : ∀ j : Fin t, 0 ≤ (μInt j : ℝ) := by
      intro j
      have hrow :
          (((intMatrix.map (Rat.castHom ℝ)) *ᵥ (fun j' : Fin (k + t) ↦ (z j' : ℝ))) +
              ((realMatrix.map (Rat.castHom ℝ)) *ᵥ Fin.append x y))
              (rowEquiv (SelectorConeLiftRow.muNonneg (n := n) (t := t) j)) ≤
            (rhs (rowEquiv (SelectorConeLiftRow.muNonneg (n := n) (t := t) j)) : ℝ) :=
        hz (rowEquiv (SelectorConeLiftRow.muNonneg (n := n) (t := t) j))
      have hnonneg : -((μInt j : ℝ)) ≤ 0 := by
        calc
          -((μInt j : ℝ)) =
            (((intMatrix.map (Rat.castHom ℝ)) *ᵥ (fun j' : Fin (k + t) ↦ (z j' : ℝ))) +
                ((realMatrix.map (Rat.castHom ℝ)) *ᵥ Fin.append x y))
                (rowEquiv (SelectorConeLiftRow.muNonneg (n := n) (t := t) j)) := (hMuNonnegEval j).symm
          _ ≤ (rhs (rowEquiv (SelectorConeLiftRow.muNonneg (n := n) (t := t) j)) : ℝ) := hrow
          _ = 0 := by simp [rhs, rowEquiv, selectorConeLiftRhs]
      linarith
    have hδInt_nonneg : ∀ i : Fin k, 0 ≤ δInt i := by
      intro i
      exact_mod_cast hδnonneg i
    have hμInt_nonneg : ∀ j : Fin t, 0 ≤ μInt j := by
      intro j
      exact_mod_cast hμnonneg j
    let δNat : Fin k → ℕ := fun i ↦ Int.toNat (δInt i)
    let μNat : Fin t → ℕ := fun j ↦ Int.toNat (μInt j)
    have hδNatCast : ∀ i : Fin k, ((δNat i : ℕ) : ℝ) = (δInt i : ℝ) := by
      intro i
      have hcastInt : (((δNat i : ℕ) : ℤ)) = δInt i := by
        simp [δNat, Int.toNat_of_nonneg (hδInt_nonneg i)]
      exact_mod_cast hcastInt
    have hμNatCast : ∀ j : Fin t, ((μNat j : ℕ) : ℝ) = (μInt j : ℝ) := by
      intro j
      have hcastInt : (((μNat j : ℕ) : ℤ)) = μInt j := by
        simp [μNat, Int.toNat_of_nonneg (hμInt_nonneg j)]
      exact_mod_cast hcastInt
    have hineqNat :
        ∀ i : Fin k,
          (A i).map (Rat.castHom ℝ) *ᵥ xParts i ≤
            (δNat i : ℝ) • (fun j : Fin (m i) ↦ (b i j : ℝ)) := by
      intro i
      rw [hδNatCast i]
      exact hineq i
    have hxeqNat :
        x =
          (∑ i : Fin k, xParts i) +
            ∑ j : Fin t, (μNat j : ℝ) • (fun l : Fin n ↦ (r j l : ℝ)) := by
      calc
        x =
            (∑ i : Fin k, xParts i) +
              ∑ j : Fin t, (μInt j : ℝ) • (fun l : Fin n ↦ (r j l : ℝ)) := hxeq
        _ =
            (∑ i : Fin k, xParts i) +
              ∑ j : Fin t, (μNat j : ℝ) • (fun l : Fin n ↦ (r j l : ℝ)) := by
                congr 1
                refine Finset.sum_congr rfl ?_
                intro j hj
                rw [hμNatCast j]
    have hδsumInt : ∑ i : Fin k, δInt i = 1 := by
      exact_mod_cast hδsum
    have hδsumNat : ∑ i : Fin k, δNat i = 1 := by
      have hcast :
          (((∑ i : Fin k, δNat i : ℕ) : ℤ)) = 1 := by
        calc
          (((∑ i : Fin k, δNat i : ℕ) : ℤ)) = ∑ i : Fin k, δInt i := by
            simp [δNat, hδInt_nonneg]
          _ = 1 := hδsumInt
      exact_mod_cast hcast
    exact
      (mem_union_add_intcone_iff_exists_selector
        hPoly hNonempty).2 ⟨xParts, δNat, μNat, hineqNat, hxeqNat, hδsumNat⟩
  · intro hx
    rcases
      (mem_union_add_intcone_iff_exists_selector
        hPoly hNonempty).1 hx with
      ⟨xParts, δNat, μNat, hineq, hxeq, hδsum⟩
    let z : Fin (k + t) → ℤ := Fin.append (fun i ↦ (δNat i : ℤ)) (fun j ↦ (μNat j : ℤ))
    let zReal : Fin (k + t) → ℝ := fun j ↦ (z j : ℝ)
    have hzRealEta :
        zReal = Fin.append (fun i : Fin k ↦ (δNat i : ℝ)) (fun j : Fin t ↦ (μNat j : ℝ)) := by
      funext j
      refine Fin.addCases ?_ ?_ j
      · intro i
        simp [z, zReal]
      · intro j
        simp [z, zReal]
    have hz :
        ((intMatrix.map (Rat.castHom ℝ)) *ᵥ zReal +
            (realMatrix.map (Rat.castHom ℝ)) *ᵥ Fin.append x (flattenSelectorParts xParts)) ≤
          fun row ↦ (rhs row : ℝ) := by
      intro row
      cases hnative : rowEquiv.symm row with
      | component i s =>
          have hrowFin' :
              row = rowEquiv (SelectorConeLiftRow.component (n := n) (t := t) i s) := by
            calc
              row = rowEquiv (rowEquiv.symm row) := by
                symm
                exact Equiv.apply_symm_apply rowEquiv row
              _ = rowEquiv (SelectorConeLiftRow.component (n := n) (t := t) i s) := by
                    rw [hnative]
          rw [hrowFin']
          calc
            ((((intMatrix.map (Rat.castHom ℝ)) *ᵥ zReal) +
                ((realMatrix.map (Rat.castHom ℝ)) *ᵥ Fin.append x (flattenSelectorParts xParts)))
                (rowEquiv (SelectorConeLiftRow.component (n := n) (t := t) i s)))
                =
              ((A i).map (Rat.castHom ℝ) *ᵥ xParts i) s +
                (((-(b i s) : ℚ) : ℝ) * (δNat i : ℝ)) := by
                  simpa [intMatrix, realMatrix, Matrix.map_apply, Matrix.of_apply, rowEquiv, z, zReal, hzRealEta, Matrix.mulVec, dotProduct,
                    add_comm, add_left_comm, add_assoc] using
                    (selectorConePackedComponentRow_eval (A := A) (b := b) (r := r) (x := x)
                      (xParts := xParts) (δ := fun i ↦ (δNat i : ℝ))
                      (μ := fun j ↦ (μNat j : ℝ)) i s)
            _ ≤ 0 := selectorConeComponentRow_le_zero hineq i s
            _ = (rhs (rowEquiv (SelectorConeLiftRow.component (n := n) (t := t) i s)) : ℝ) := by
                  simp [rhs, rowEquiv, selectorConeLiftRhs]
      | xEqLe l =>
          have hrowFin' :
              row = rowEquiv (SelectorConeLiftRow.xEqLe (n := n) (t := t) l) := by
            calc
              row = rowEquiv (rowEquiv.symm row) := by
                symm
                exact Equiv.apply_symm_apply rowEquiv row
              _ = rowEquiv (SelectorConeLiftRow.xEqLe (n := n) (t := t) l) := by
                    rw [hnative]
          rw [hrowFin']
          have hcoord : x l = ∑ i : Fin k, xParts i l + ∑ j : Fin t, (μNat j : ℝ) * (r j l : ℝ) :=
            selectorConeCoordinateReconstruction hxeq l
          have hrowLe :
              x l - (∑ i : Fin k, xParts i l) - ∑ j : Fin t, (μNat j : ℝ) * (r j l : ℝ) ≤ 0 := by
            linarith
          calc
            ((((intMatrix.map (Rat.castHom ℝ)) *ᵥ zReal) +
                ((realMatrix.map (Rat.castHom ℝ)) *ᵥ Fin.append x (flattenSelectorParts xParts)))
                (rowEquiv (SelectorConeLiftRow.xEqLe (n := n) (t := t) l)))
                =
              x l - (∑ i : Fin k, xParts i l) - ∑ j : Fin t, (μNat j : ℝ) * (r j l : ℝ) := by
                  simpa [intMatrix, realMatrix, Matrix.map_apply, Matrix.of_apply, rowEquiv, z, zReal, hzRealEta, Matrix.mulVec, dotProduct,
                    add_comm, add_left_comm, add_assoc] using
                    (selectorConePackedXEqLeRow_eval (A := A) (b := b) (r := r) (x := x)
                      (xParts := xParts) (δ := fun i ↦ (δNat i : ℝ))
                      (μ := fun j ↦ (μNat j : ℝ)) l)
            _ ≤ 0 := hrowLe
            _ = (rhs (rowEquiv (SelectorConeLiftRow.xEqLe (n := n) (t := t) l)) : ℝ) := by
                  simp [rhs, rowEquiv, selectorConeLiftRhs]
      | xEqGe l =>
          have hrowFin' :
              row = rowEquiv (SelectorConeLiftRow.xEqGe (n := n) (t := t) l) := by
            calc
              row = rowEquiv (rowEquiv.symm row) := by
                symm
                exact Equiv.apply_symm_apply rowEquiv row
              _ = rowEquiv (SelectorConeLiftRow.xEqGe (n := n) (t := t) l) := by
                    rw [hnative]
          rw [hrowFin']
          have hcoord : x l = ∑ i : Fin k, xParts i l + ∑ j : Fin t, (μNat j : ℝ) * (r j l : ℝ) :=
            selectorConeCoordinateReconstruction hxeq l
          have hrowGe :
              -x l + (∑ i : Fin k, xParts i l) + ∑ j : Fin t, (μNat j : ℝ) * (r j l : ℝ) ≤ 0 := by
            linarith
          calc
            ((((intMatrix.map (Rat.castHom ℝ)) *ᵥ zReal) +
                ((realMatrix.map (Rat.castHom ℝ)) *ᵥ Fin.append x (flattenSelectorParts xParts)))
                (rowEquiv (SelectorConeLiftRow.xEqGe (n := n) (t := t) l)))
                =
              -x l + (∑ i : Fin k, xParts i l) + ∑ j : Fin t, (μNat j : ℝ) * (r j l : ℝ) := by
                  simpa [intMatrix, realMatrix, Matrix.map_apply, Matrix.of_apply, rowEquiv, z, zReal, hzRealEta, Matrix.mulVec, dotProduct,
                    add_comm, add_left_comm, add_assoc] using
                    (selectorConePackedXEqGeRow_eval (A := A) (b := b) (r := r) (x := x)
                      (xParts := xParts) (δ := fun i ↦ (δNat i : ℝ))
                      (μ := fun j ↦ (μNat j : ℝ)) l)
            _ ≤ 0 := hrowGe
            _ = (rhs (rowEquiv (SelectorConeLiftRow.xEqGe (n := n) (t := t) l)) : ℝ) := by
                  simp [rhs, rowEquiv, selectorConeLiftRhs]
      | selectorSumLe =>
          have hrowFin' :
              row = rowEquiv (SelectorConeLiftRow.selectorSumLe (n := n) (t := t)) := by
            calc
              row = rowEquiv (rowEquiv.symm row) := by
                symm
                exact Equiv.apply_symm_apply rowEquiv row
              _ = rowEquiv (SelectorConeLiftRow.selectorSumLe (n := n) (t := t)) := by
                    rw [hnative]
          rw [hrowFin']
          have hrowLe : ∑ i : Fin k, (δNat i : ℝ) ≤ 1 := by
            exact_mod_cast hδsum.le
          calc
            ((((intMatrix.map (Rat.castHom ℝ)) *ᵥ zReal) +
                ((realMatrix.map (Rat.castHom ℝ)) *ᵥ Fin.append x (flattenSelectorParts xParts)))
                (rowEquiv (SelectorConeLiftRow.selectorSumLe (n := n) (t := t))))
                = ∑ i : Fin k, (δNat i : ℝ) := by
                    simpa [intMatrix, realMatrix, Matrix.map_apply, Matrix.of_apply, rowEquiv, z, zReal, hzRealEta, Matrix.mulVec, dotProduct,
                      add_comm, add_left_comm, add_assoc] using
                      (selectorConePackedSelectorSumLeRow_eval (A := A) (b := b) (r := r) (x := x)
                        (xParts := xParts) (δ := fun i ↦ (δNat i : ℝ))
                        (μ := fun j ↦ (μNat j : ℝ)))
            _ ≤ 1 := hrowLe
            _ = (rhs (rowEquiv (SelectorConeLiftRow.selectorSumLe (n := n) (t := t))) : ℝ) := by
                  simp [rhs, rowEquiv, selectorConeLiftRhs]
      | selectorSumGe =>
          have hrowFin' :
              row = rowEquiv (SelectorConeLiftRow.selectorSumGe (n := n) (t := t)) := by
            calc
              row = rowEquiv (rowEquiv.symm row) := by
                symm
                exact Equiv.apply_symm_apply rowEquiv row
              _ = rowEquiv (SelectorConeLiftRow.selectorSumGe (n := n) (t := t)) := by
                    rw [hnative]
          rw [hrowFin']
          have hrowGe : -(∑ i : Fin k, (δNat i : ℝ)) ≤ -1 := by
            have hδsumReal : ∑ i : Fin k, (δNat i : ℝ) = 1 := by
              exact_mod_cast hδsum
            linarith
          calc
            ((((intMatrix.map (Rat.castHom ℝ)) *ᵥ zReal) +
                ((realMatrix.map (Rat.castHom ℝ)) *ᵥ Fin.append x (flattenSelectorParts xParts)))
                (rowEquiv (SelectorConeLiftRow.selectorSumGe (n := n) (t := t))))
                = -(∑ i : Fin k, (δNat i : ℝ)) := by
                    simpa [intMatrix, realMatrix, Matrix.map_apply, Matrix.of_apply, rowEquiv, z, zReal, hzRealEta, Matrix.mulVec, dotProduct,
                      add_comm, add_left_comm, add_assoc] using
                      (selectorConePackedSelectorSumGeRow_eval (A := A) (b := b) (r := r) (x := x)
                        (xParts := xParts) (δ := fun i ↦ (δNat i : ℝ))
                        (μ := fun j ↦ (μNat j : ℝ)))
            _ ≤ -1 := hrowGe
            _ = (rhs (rowEquiv (SelectorConeLiftRow.selectorSumGe (n := n) (t := t))) : ℝ) := by
                  simp [rhs, rowEquiv, selectorConeLiftRhs]
      | deltaNonneg i =>
          have hrowFin' :
              row = rowEquiv (SelectorConeLiftRow.deltaNonneg (n := n) (t := t) i) := by
            calc
              row = rowEquiv (rowEquiv.symm row) := by
                symm
                exact Equiv.apply_symm_apply rowEquiv row
              _ = rowEquiv (SelectorConeLiftRow.deltaNonneg (n := n) (t := t) i) := by
                    rw [hnative]
          rw [hrowFin']
          have hrowNonneg : -((δNat i : ℝ)) ≤ 0 := by
            exact neg_nonpos.mpr (by exact_mod_cast Nat.zero_le (δNat i))
          calc
            ((((intMatrix.map (Rat.castHom ℝ)) *ᵥ zReal) +
                ((realMatrix.map (Rat.castHom ℝ)) *ᵥ Fin.append x (flattenSelectorParts xParts)))
                (rowEquiv (SelectorConeLiftRow.deltaNonneg (n := n) (t := t) i)))
                = -((δNat i : ℝ)) := by
                    simpa [intMatrix, realMatrix, Matrix.map_apply, Matrix.of_apply, rowEquiv, z, zReal, hzRealEta, Matrix.mulVec, dotProduct,
                      add_comm, add_left_comm, add_assoc] using
                      (selectorConePackedDeltaNonnegRow_eval (A := A) (b := b) (r := r) (x := x)
                        (xParts := xParts) (δ := fun i ↦ (δNat i : ℝ))
                        (μ := fun j ↦ (μNat j : ℝ)) i)
            _ ≤ 0 := hrowNonneg
            _ = (rhs (rowEquiv (SelectorConeLiftRow.deltaNonneg (n := n) (t := t) i)) : ℝ) := by
                  simp [rhs, rowEquiv, selectorConeLiftRhs]
      | muNonneg j =>
          have hrowFin' :
              row = rowEquiv (SelectorConeLiftRow.muNonneg (n := n) (t := t) j) := by
            calc
              row = rowEquiv (rowEquiv.symm row) := by
                symm
                exact Equiv.apply_symm_apply rowEquiv row
              _ = rowEquiv (SelectorConeLiftRow.muNonneg (n := n) (t := t) j) := by
                    rw [hnative]
          rw [hrowFin']
          have hrowNonneg : -((μNat j : ℝ)) ≤ 0 := by
            exact neg_nonpos.mpr (by exact_mod_cast Nat.zero_le (μNat j))
          calc
            ((((intMatrix.map (Rat.castHom ℝ)) *ᵥ zReal) +
                ((realMatrix.map (Rat.castHom ℝ)) *ᵥ Fin.append x (flattenSelectorParts xParts)))
                (rowEquiv (SelectorConeLiftRow.muNonneg (n := n) (t := t) j)))
                = -((μNat j : ℝ)) := by
                    simpa [intMatrix, realMatrix, Matrix.map_apply, Matrix.of_apply, rowEquiv, z, zReal, hzRealEta, Matrix.mulVec, dotProduct,
                      add_comm, add_left_comm, add_assoc] using
                      (selectorConePackedMuNonnegRow_eval (A := A) (b := b) (r := r) (x := x)
                        (xParts := xParts) (δ := fun i ↦ (δNat i : ℝ))
                        (μ := fun j ↦ (μNat j : ℝ)) j)
            _ ≤ 0 := hrowNonneg
            _ = (rhs (rowEquiv (SelectorConeLiftRow.muNonneg (n := n) (t := t) j)) : ℝ) := by
                  simp [rhs, rowEquiv, selectorConeLiftRhs]
    refine ⟨flattenSelectorParts xParts, z, ?_⟩
    rw [selectorConeWitnessPolyhedron, mem_rational_mixed_polyhedron_iff]
    exact hz

/-- A finite union of rational polytope pieces translated by one
finitely generated integral cone is mixed integer linear representable. -/
lemma is_mixed_integer_linear_representable_of_union_add_intcone
    {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS :
      ∃ k t : ℕ,
        ∃ P : Fin k → Set (Fin n → ℝ),
          ∃ r : Fin t → Fin n → ℤ,
            (∀ i : Fin k, (P i).IsRationalPolytope) ∧
              S = (⋃ i : Fin k, P i) + integral_intcone r) :
    is_mixed_integer_linear_representable S := by
  rcases hS with ⟨k, t, P, r, hP, hrepr⟩
  rcases exists_reindexedNonemptyRationalPolytopeFamily P hP with
    ⟨k', P', hP', hP'_nonempty, hUnion⟩
  rcases exists_rationalMatrixPolyhedronDescriptions hP' with
    ⟨m, A, b, hAb⟩
  have hPoly :
      ∀ i : Fin k', (rational_matrix_polyhedron (A i) (b i)).IsRationalPolytope := by
    intro i
    rw [← hAb i]
    exact hP' i
  have hNonempty :
      ∀ i : Fin k', (rational_matrix_polyhedron (A i) (b i)).Nonempty := by
    intro i
    rw [← hAb i]
    exact hP'_nonempty i
  have hUnionMatrix :
      (⋃ i : Fin k', P' i) = ⋃ i : Fin k', rational_matrix_polyhedron (A i) (b i) := by
    -- Rewrite each reindexed rational polytope piece by its chosen rational matrix description.
    ext x
    constructor
    · intro hx
      rcases Set.mem_iUnion.1 hx with ⟨i, hxi⟩
      refine Set.mem_iUnion.2 ⟨i, ?_⟩
      rw [hAb i] at hxi
      exact hxi
    · intro hx
      rcases Set.mem_iUnion.1 hx with ⟨i, hxi⟩
      refine Set.mem_iUnion.2 ⟨i, ?_⟩
      rw [hAb i]
      exact hxi
  have hProj :
      mixed_integer_x_projection (selectorConeWitnessPolyhedron m A b r) =
        (⋃ i : Fin k', rational_matrix_polyhedron (A i) (b i)) + integral_intcone r := by
    -- The direct selector/cone witness projects exactly to the matrix-described union-plus-cone
    -- surface.
    ext x
    exact mem_selectorConeWitnessProjection_iff m A b r hPoly hNonempty
  rw [is_mixed_integer_linear_representable_iff]
  refine ⟨selectorConeRealAuxDim k' n, k' + t, selectorConeWitnessPolyhedron m A b r, ?_, ?_⟩
  · -- The selector/cone witness is rational mixed polyhedral by construction.
    exact selectorConeWitnessPolyhedron_isRationalMixedPolyhedron m A b r
  · -- Compare the source union-plus-cone description to the selector-lift projection.
    calc
      S = (⋃ i : Fin k, P i) + integral_intcone r := hrepr
      _ = (⋃ i : Fin k', P' i) + integral_intcone r := by
        rw [hUnion]
      _ = (⋃ i : Fin k', rational_matrix_polyhedron (A i) (b i)) + integral_intcone r := by
        rw [hUnionMatrix]
      _ = mixed_integer_x_projection (selectorConeWitnessPolyhedron m A b r) := hProj.symm
