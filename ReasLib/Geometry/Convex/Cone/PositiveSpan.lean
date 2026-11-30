module

public import ReasLib.Analysis.Convex.Cone
public import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Choose

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yuhao Jiang, Zaiwen Wen
-/

/-! # Positive combinations and cone hulls -/

@[expose] public section

open scoped BigOperators Pointwise

/-- Finite positive linear combinations from add-closure and positive scalar closure. -/
private lemma pos_linear_combo_mem_of_add_closed_and_pos_smul_closed (n : Nat) (K : Set (Fin n → Real))
    (hadd : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K)
    (hsmul : ∀ x ∈ K, ∀ t : Real, 0 < t → t • x ∈ K) :
    ∀ m : Nat, ∀ x : Fin (m + 1) → Fin n → Real, ∀ w : Fin (m + 1) → Real,
      (∀ i, x i ∈ K) → (∀ i, 0 < w i) → (∑ i, w i • x i) ∈ K := by
  intro m
  induction m with
  | zero =>
      intro x w hx hw
      have hx0 : x 0 ∈ K := hx 0
      have hw0 : 0 < w 0 := hw 0
      simpa [Fin.sum_univ_one] using hsmul (x 0) hx0 (w 0) hw0
  | succ m ih =>
      intro x w hx hw
      have hhead : w 0 • x 0 ∈ K := hsmul (x 0) (hx 0) (w 0) (hw 0)
      have htail :
          (∑ i : Fin (m + 1), w (Fin.succ i) • x (Fin.succ i)) ∈ K := by
        apply ih
        · intro i
          exact hx (Fin.succ i)
        · intro i
          exact hw (Fin.succ i)
      have hsum :
          (∑ i : Fin (m + 2), w i • x i) =
            w 0 • x 0 + ∑ i : Fin (m + 1), w (Fin.succ i) • x (Fin.succ i) := by
        simp [Fin.sum_univ_succ]
      simpa [hsum] using hadd (w 0 • x 0) hhead
        (∑ i : Fin (m + 1), w (Fin.succ i) • x (Fin.succ i)) htail

/-- Positive scaling follows from closure under positive linear combinations. -/
private lemma pos_smul_closed_of_pos_linear_combinations (n : Nat) (K : Set (Fin n → Real))
    (hcomb :
      ∀ m : Nat, ∀ x : Fin (m + 1) → Fin n → Real, ∀ w : Fin (m + 1) → Real,
        (∀ i, x i ∈ K) → (∀ i, 0 < w i) → (∑ i, w i • x i) ∈ K) :
    ∀ x ∈ K, ∀ t : Real, 0 < t → t • x ∈ K := by
  intro x hx t ht
  have hx' : ∀ i : Fin 1, (fun _ : Fin 1 => x) i ∈ K := by
    intro i
    simpa using hx
  have hw' : ∀ i : Fin 1, 0 < (fun _ : Fin 1 => t) i := by
    intro i
    simpa using ht
  have hcomb' := hcomb 0 (fun _ : Fin 1 => x) (fun _ : Fin 1 => t) hx' hw'
  simpa [Fin.sum_univ_one] using hcomb'

/-- Add-closure follows from closure under positive linear combinations. -/
private lemma add_closed_of_pos_linear_combinations (n : Nat) (K : Set (Fin n → Real))
    (hcomb :
      ∀ m : Nat, ∀ x : Fin (m + 1) → Fin n → Real, ∀ w : Fin (m + 1) → Real,
        (∀ i, x i ∈ K) → (∀ i, 0 < w i) → (∑ i, w i • x i) ∈ K) :
    ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K := by
  intro x hx y hy
  have hx' : ∀ i : Fin 2, (fun i : Fin 2 => if i = 0 then x else y) i ∈ K := by
    intro i
    fin_cases i <;> simp [hx, hy]
  have hw' : ∀ i : Fin 2, 0 < (fun _ : Fin 2 => (1 : Real)) i := by
    intro i
    simp
  have hcomb' :=
    hcomb 1 (fun i : Fin 2 => if i = 0 then x else y) (fun _ : Fin 2 => (1 : Real)) hx' hw'
  simpa [Fin.sum_univ_two] using hcomb'

/-- A subset of `Real^n` is a convex cone if and only if it contains all the
positive linear combinations of its elements, i.e. sums `λ₁ x₁ + ⋯ + λ_m x_m` with `λ_i > 0`. -/
theorem isConvexCone_iff_contains_pos_linear_combinations (n : Nat) (K : Set (Fin n → Real)) :
    IsConvexCone n K ↔
      ∀ m : Nat, ∀ x : Fin (m + 1) → Fin n → Real, ∀ w : Fin (m + 1) → Real,
        (∀ i, x i ∈ K) →
        (∀ i, 0 < w i) →
        (∑ i, w i • x i) ∈ K := by
  constructor
  · intro hK
    rcases (isConvexCone_iff_add_closed_and_pos_smul_closed n K).1 hK with ⟨hadd, hsmul⟩
    exact pos_linear_combo_mem_of_add_closed_and_pos_smul_closed n K hadd hsmul
  · intro hcomb
    have hsmul :
        ∀ x ∈ K, ∀ t : Real, 0 < t → t • x ∈ K :=
      pos_smul_closed_of_pos_linear_combinations n K hcomb
    have hadd :
        ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K :=
      add_closed_of_pos_linear_combinations n K hcomb
    exact (isConvexCone_iff_add_closed_and_pos_smul_closed n K).2 ⟨hadd, hsmul⟩

/-- A point is a positive linear combination of a nonempty finite family of elements of a set. -/
def IsPosLinearCombination {E : Type*} [AddCommMonoid E] [Module ℝ E] (S : Set E) (y : E) : Prop :=
  ∃ m : Nat, ∃ x : Fin (m + 1) → E, ∃ w : Fin (m + 1) → Real,
    (∀ i, x i ∈ S) ∧ (∀ i, 0 < w i) ∧ y = ∑ i, w i • x i

/-- Positive linear combinations are closed under positive scaling. -/
lemma isPosLinearCombination_smul {E : Type*} [AddCommMonoid E] [Module ℝ E] (S : Set E)
    {y : E} (hy : IsPosLinearCombination S y)
    {t : Real} (ht : 0 < t) :
    IsPosLinearCombination S (t • y) := by
  rcases hy with ⟨m, x, w, hx, hw, rfl⟩
  refine ⟨m, x, (fun i => t * w i), hx, ?_, ?_⟩
  · intro i
    exact mul_pos ht (hw i)
  · calc
      t • (∑ i, w i • x i) = ∑ i, t • (w i • x i) := by
        simpa using
          (Finset.smul_sum (s:=Finset.univ) (f:=fun i => w i • x i) (r:=t))
      _ = ∑ i, (t * w i) • x i := by
        simp [smul_smul]

/-- The sum of two positive linear combinations is a positive linear combination. -/
lemma isPosLinearCombination_add {E : Type*} [AddCommMonoid E] [Module ℝ E] (S : Set E)
    {y₁ y₂ : E} (hy₁ : IsPosLinearCombination S y₁)
    (hy₂ : IsPosLinearCombination S y₂) :
    IsPosLinearCombination S (y₁ + y₂) := by
  rcases hy₁ with ⟨m1, x1, w1, hx1, hw1, rfl⟩
  rcases hy₂ with ⟨m2, x2, w2, hx2, hw2, rfl⟩
  set m' : Nat := m1 + m2 + 1
  have hm : m' + 1 = (m1 + 1) + (m2 + 1) := by
    simp [m', Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  let e : Fin (m' + 1) ≃ Fin ((m1 + 1) + (m2 + 1)) := finCongr hm
  let x' : Fin (m' + 1) → E := fun i => (Fin.append x1 x2) (e i)
  let w' : Fin (m' + 1) → Real := fun i => (Fin.append w1 w2) (e i)
  have hx' : ∀ i, x' i ∈ S := by
    have hx'' : ∀ i : Fin ((m1 + 1) + (m2 + 1)), (Fin.append x1 x2) i ∈ S := by
      intro i
      refine (Fin.addCases (m:=m1 + 1) (n:=m2 + 1) ?_ ?_ i)
      · intro i
        simpa using hx1 i
      · intro i
        simpa using hx2 i
    intro i
    simpa [x'] using hx'' (e i)
  have hw' : ∀ i, 0 < w' i := by
    have hw'' : ∀ i : Fin ((m1 + 1) + (m2 + 1)), 0 < (Fin.append w1 w2) i := by
      intro i
      refine (Fin.addCases (m:=m1 + 1) (n:=m2 + 1) ?_ ?_ i)
      · intro i
        simpa using hw1 i
      · intro i
        simpa using hw2 i
    intro i
    simpa [w'] using hw'' (e i)
  have hsum'' :
      (∑ i : Fin ((m1 + 1) + (m2 + 1)), (Fin.append w1 w2) i • (Fin.append x1 x2) i) =
        (∑ i : Fin (m1 + 1), w1 i • x1 i) + (∑ i : Fin (m2 + 1), w2 i • x2 i) := by
    simpa using
      (Fin.sum_univ_add (f:=fun i => (Fin.append w1 w2) i • (Fin.append x1 x2) i)
        (a:=m1 + 1) (b:=m2 + 1))
  have hsum_cast :
      (∑ i : Fin (m' + 1), w' i • x' i) =
        ∑ i : Fin ((m1 + 1) + (m2 + 1)), (Fin.append w1 w2) i • (Fin.append x1 x2) i := by
    simpa [x', w'] using
      (Equiv.sum_comp e (fun i => (Fin.append w1 w2) i • (Fin.append x1 x2) i))
  have hsum' :
      (∑ i : Fin (m' + 1), w' i • x' i) =
        (∑ i : Fin (m1 + 1), w1 i • x1 i) + (∑ i : Fin (m2 + 1), w2 i • x2 i) := by
    exact hsum_cast.trans hsum''
  refine ⟨m', x', w', hx', hw', ?_⟩
  exact hsum'.symm

/-- The positive linear combinations of elements of `S` form the smallest convex cone containing
`S`, with a nonempty family of summands required for each combination. -/
theorem positiveLinearCombinationCone_isSmallest (n : Nat) (S : Set (Fin n → Real)) :
    let K : Set (Fin n → Real) :=
      {y : Fin n → Real |
        ∃ m : Nat, ∃ x : Fin (m + 1) → Fin n → Real, ∃ w : Fin (m + 1) → Real,
          (∀ i, x i ∈ S) ∧ (∀ i, 0 < w i) ∧ y = ∑ i, w i • x i}
    ; IsConvexCone n K ∧ S ⊆ K ∧
      ∀ K' : Set (Fin n → Real), IsConvexCone n K' → S ⊆ K' → K ⊆ K' := by
  let K : Set (Fin n → Real) :=
    {y : Fin n → Real |
      ∃ m : Nat, ∃ x : Fin (m + 1) → Fin n → Real, ∃ w : Fin (m + 1) → Real,
        (∀ i, x i ∈ S) ∧ (∀ i, 0 < w i) ∧ y = ∑ i, w i • x i}
  have hK : IsConvexCone n K := by
    have hadd : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K := by
      intro x hx y hy
      have hx' : IsPosLinearCombination S x := by
        simpa [K, IsPosLinearCombination] using hx
      have hy' : IsPosLinearCombination S y := by
        simpa [K, IsPosLinearCombination] using hy
      have hxy : IsPosLinearCombination S (x + y) :=
        isPosLinearCombination_add S hx' hy'
      simpa [K, IsPosLinearCombination] using hxy
    have hsmul : ∀ x ∈ K, ∀ t : Real, 0 < t → t • x ∈ K := by
      intro x hx t ht
      have hx' : IsPosLinearCombination S x := by
        simpa [K, IsPosLinearCombination] using hx
      have htx : IsPosLinearCombination S (t • x) :=
        isPosLinearCombination_smul S hx' ht
      simpa [K, IsPosLinearCombination] using htx
    exact (isConvexCone_iff_add_closed_and_pos_smul_closed n K).2 ⟨hadd, hsmul⟩
  have hS : S ⊆ K := by
    intro x hx
    refine ⟨0, (fun _ : Fin 1 => x), (fun _ : Fin 1 => (1 : Real)), ?_, ?_, ?_⟩
    · intro i
      simpa using hx
    · intro i
      simp
    · simp
  have hmin :
      ∀ K' : Set (Fin n → Real), IsConvexCone n K' → S ⊆ K' → K ⊆ K' := by
    intro K' hK' hSK' y hy
    rcases hy with ⟨m, x, w, hxS, hwpos, rfl⟩
    have hcomb := (isConvexCone_iff_contains_pos_linear_combinations n K').1 hK'
    have hxK' : ∀ i, x i ∈ K' := fun i => hSK' (hxS i)
    exact hcomb m x w hxK' hwpos
  dsimp [K]
  exact ⟨hK, hS, hmin⟩

/-- The positive scalar multiples of points of a convex set form its smallest convex cone. -/
theorem positiveScalarCone_isSmallest (n : Nat) (C : Set (Fin n → ℝ))
    (hC : Convex ℝ C) :
    let K : Set (Fin n → ℝ) :=
      {y | ∃ x ∈ C, ∃ t : ℝ, 0 < t ∧ y = t • x}
    IsConvexCone n K ∧ C ⊆ K ∧
      ∀ K' : Set (Fin n → ℝ), IsConvexCone n K' → C ⊆ K' → K ⊆ K' := by
  dsimp only
  have hEq : {y : Fin n → ℝ | ∃ x ∈ C, ∃ t : ℝ, 0 < t ∧ y = t • x} =
      (ConvexCone.hull ℝ C : Set (Fin n → ℝ)) := by
    ext y
    rw [Set.mem_ofPred_eq, SetLike.mem_coe, ConvexCone.mem_hull_of_convex hC]
    constructor
    · rintro ⟨x, hx, t, ht, rfl⟩
      exact ⟨t, ht, x, hx, rfl⟩
    · rintro ⟨t, ht, x, hx, rfl⟩
      exact ⟨x, hx, t, ht, rfl⟩
  rw [hEq]
  refine ⟨⟨fun x hx t ht => (ConvexCone.hull ℝ C).smul_mem ht hx,
    (ConvexCone.hull ℝ C).convex⟩, ConvexCone.subset_hull, ?_⟩
  intro K' hK' hCK'
  exact ConvexCone.hull_min (C := hK'.toConvexCone) hCK'

/-- The nonnegative ray generated by a set. -/
def rayNonneg (n : Nat) (S : Set (Fin n → Real)) : Set (Fin n → Real) :=
  {y : Fin n → Real | ∃ x ∈ S, ∃ t : Real, 0 ≤ t ∧ y = t • x}

/-- Inserting zero into the positive convex-cone hull gives the pointed cone hull. -/
theorem insert_zero_convexCone_hull_eq_pointedCone_hull (n : Nat) (S : Set (Fin n → ℝ)) :
    insert 0 (ConvexCone.hull ℝ S : Set (Fin n → ℝ)) =
      (PointedCone.hull ℝ S : Set (Fin n → ℝ)) := by
  let H := ConvexCone.hull ℝ S
  let K : PointedCone ℝ (Fin n → ℝ) :=
    { carrier := insert 0 (H : Set (Fin n → ℝ))
      zero_mem' := Set.mem_insert _ _
      add_mem' := by
        intro x y hx hy
        rcases Set.mem_insert_iff.mp hx with rfl | hx
        · simpa only [zero_add] using hy
        rcases Set.mem_insert_iff.mp hy with rfl | hy
        · simpa only [add_zero] using Set.mem_insert_of_mem 0 hx
        · exact Set.mem_insert_of_mem 0 (H.add_mem hx hy)
      smul_mem' := by
        intro t x hx
        rcases Set.mem_insert_iff.mp hx with rfl | hx
        · simpa only [smul_zero] using Set.mem_insert 0 (H : Set (Fin n → ℝ))
        change (t : ℝ) • x ∈ insert 0 (H : Set (Fin n → ℝ))
        by_cases ht : (t : ℝ) = 0
        · rw [ht, zero_smul]
          exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem 0 (H.smul_mem (lt_of_le_of_ne t.2 (Ne.symm ht)) hx) }
  apply Set.Subset.antisymm
  · have hH : H ≤ (PointedCone.hull ℝ S).toConvexCone :=
      ConvexCone.hull_min PointedCone.subset_hull
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact (PointedCone.hull ℝ S).zero_mem
    · exact hH hx
  · exact Submodule.span_le.mpr (fun x hx => show x ∈ K from
      Set.mem_insert_of_mem 0 (ConvexCone.subset_hull hx))

/-- Every nonnegative scalar multiple of an element of a set belongs to its
origin-adjoined convex cone hull. -/
theorem rayNonneg_subset_convexConeGenerated (n : Nat) (S : Set (Fin n → ℝ)) :
    rayNonneg n S ⊆ insert 0 (ConvexCone.hull ℝ S : Set (Fin n → ℝ)) := by
  rw [insert_zero_convexCone_hull_eq_pointedCone_hull]
  rintro _ ⟨x, hx, t, ht, rfl⟩
  exact (PointedCone.hull ℝ S).smul_mem ht (PointedCone.subset_hull hx)

/-- The convex cone hull remains convex after adjoining the origin. -/
theorem convexConeGenerated_convex (n : Nat) (S : Set (Fin n → ℝ)) :
    Convex ℝ (insert 0 (ConvexCone.hull ℝ S : Set (Fin n → ℝ))) := by
  rw [insert_zero_convexCone_hull_eq_pointedCone_hull]
  exact (PointedCone.hull ℝ S).convex

/-- Positive scaling sends the nonnegative ray into itself. -/
lemma smul_rayNonneg_subset (n : Nat) (S : Set (Fin n → Real)) {t : Real} (ht : 0 < t) :
    t • rayNonneg n S ⊆ rayNonneg n S := by
  intro y hy
  rcases hy with ⟨y', hy', rfl⟩
  rcases hy' with ⟨x, hxS, r, hr, rfl⟩
  refine ⟨x, hxS, t * r, ?_, by simp [smul_smul]⟩
  exact mul_nonneg (le_of_lt ht) hr

/-- The convex hull of the ray is closed under positive scaling. -/
lemma convexHull_rayNonneg_smul_closed (n : Nat) (S : Set (Fin n → Real)) :
    ∀ x ∈ convexHull Real (rayNonneg n S), ∀ t : Real, 0 < t →
      t • x ∈ convexHull Real (rayNonneg n S) := by
  intro x hx t ht
  have hx' : t • x ∈ t • convexHull Real (rayNonneg n S) := ⟨x, hx, rfl⟩
  rw [← convexHull_smul] at hx'
  exact convexHull_mono (smul_rayNonneg_subset n S ht) hx'

/-- The convex hull of the ray is closed under addition. -/
lemma convexHull_rayNonneg_add_closed (n : Nat) (S : Set (Fin n → Real)) :
    ∀ x ∈ convexHull Real (rayNonneg n S), ∀ y ∈ convexHull Real (rayNonneg n S),
      x + y ∈ convexHull Real (rayNonneg n S) := by
  intro x hx y hy
  have hhalf : (0 : Real) < 1 / 2 := by norm_num
  have hsum : (1 / 2 : Real) + 1 / 2 = 1 := by norm_num
  have hmid := convex_iff_forall_pos.mp (convex_convexHull Real (rayNonneg n S))
    hx hy hhalf hhalf hsum
  have htwo := convexHull_rayNonneg_smul_closed n S _ hmid 2 (by norm_num)
  have hcoeff : (2 : Real) * (1 / 2) = 1 := by norm_num
  simpa only [smul_add, smul_smul, hcoeff, one_smul] using htwo

/-- For nonempty `S`, the convex cone hull with the origin adjoined equals the convex hull of
its nonnegative rays. -/
theorem insert_zero_convexCone_hull_eq_convexHull_rayNonneg (n : Nat) (S : Set (Fin n → Real))
    (hS : S.Nonempty) :
    insert 0 (ConvexCone.hull Real S : Set (Fin n → Real)) =
      convexHull Real (rayNonneg n S) := by
  refine subset_antisymm ?_ ?_
  · let K : ConvexCone Real (Fin n → Real) :=
      { carrier := convexHull Real (rayNonneg n S)
        smul_mem' := by
          intro c hc x hx
          exact convexHull_rayNonneg_smul_closed n S x hx c hc
        add_mem' := by
          intro x hx y hy
          exact convexHull_rayNonneg_add_closed n S x hx y hy }
    have hSsub : S ⊆ (K : Set (Fin n → Real)) := by
      intro x hx
      have hxray : x ∈ rayNonneg n S := by
        refine ⟨x, hx, 1, by norm_num, by simp⟩
      exact (subset_convexHull (𝕜:=Real) (s:=rayNonneg n S)) hxray
    have hHullSub : (ConvexCone.hull Real S : Set (Fin n → Real)) ⊆ K := by
      intro x hx
      exact (ConvexCone.hull_min (s:=S) (C:=K) hSsub) hx
    rcases hS with ⟨x0, hx0⟩
    have h0ray : (0 : Fin n → Real) ∈ rayNonneg n S := by
      refine ⟨x0, hx0, 0, le_rfl, ?_⟩
      simp
    have h0conv : (0 : Fin n → Real) ∈ convexHull Real (rayNonneg n S) :=
      (subset_convexHull (𝕜:=Real) (s:=rayNonneg n S)) h0ray
    intro y hy
    have hy' : y = 0 ∨ y ∈ (ConvexCone.hull Real S : Set (Fin n → Real)) := Set.mem_insert_iff.mp hy
    cases hy' with
    | inl hy0 =>
        subst hy0
        simpa using h0conv
    | inr hyHull =>
        exact hHullSub hyHull
  · have hconv : Convex Real (insert 0 (ConvexCone.hull Real S : Set (Fin n → Real))) :=
      convexConeGenerated_convex n S
    have hsubset : rayNonneg n S ⊆ insert 0 (ConvexCone.hull Real S : Set (Fin n → Real)) :=
      rayNonneg_subset_convexConeGenerated n S
    exact convexHull_min hsubset hconv

/-- Reading off the `0`-th coordinate of a `Fin.cons` equality gives the normalization
`∑ w = 1`. -/
private lemma convexConeSection_sum_weights_eq_one_of_cons_eq {n m : Nat}
    {y : Fin n → Real} {x : Fin (m + 1) → Fin n → Real} {w : Fin (m + 1) → Real}
    (h :
      (Fin.cons (n := n) (α := fun _ : Fin (n + 1) => Real) (1 : Real) y) =
        ∑ i : Fin (m + 1),
          w i • (Fin.cons (n := n) (α := fun _ : Fin (n + 1) => Real) (1 : Real) (x i))) :
    (∑ i : Fin (m + 1), w i) = 1 := by
  have h0 := congrArg (fun f : Fin (n + 1) → Real => f 0) h
  have : (1 : Real) = ∑ i : Fin (m + 1), w i := by
    simpa [Finset.sum_apply, smul_eq_mul, mul_assoc] using h0
  simpa using this.symm

/-- Reading off the tail coordinates of a `Fin.cons` equality gives the corresponding
weighted-sum identity in `Fin n → ℝ`. -/
private lemma convexConeSection_tail_eq_sum_smul_of_cons_eq {n m : Nat}
    {y : Fin n → Real} {x : Fin (m + 1) → Fin n → Real} {w : Fin (m + 1) → Real}
    (h :
      (Fin.cons (n := n) (α := fun _ : Fin (n + 1) => Real) (1 : Real) y) =
        ∑ i : Fin (m + 1),
          w i • (Fin.cons (n := n) (α := fun _ : Fin (n + 1) => Real) (1 : Real) (x i))) :
    y = ∑ i : Fin (m + 1), w i • x i := by
  funext j
  have hj := congrArg (fun f : Fin (n + 1) → Real => f (Fin.succ j)) h
  simpa [Finset.sum_apply, smul_eq_mul, mul_assoc] using hj

/-- Every convex set `C ⊆ ℝ^n` can be realized as a cross-section of a
convex cone in a higher-dimensional space: there exists a convex cone `K ⊆ ℝ^{n+1}` such that
`C = {x ∈ ℝ^n | (1, x) ∈ K}`. -/
theorem Convex.exists_convexCone_section_eq (n : Nat) (C : Set (Fin n → Real)) (hC : Convex Real C) :
    ∃ K : Set (Fin (n + 1) → Real),
      IsConvexCone (n + 1) K ∧ C = {x : Fin n → Real | Fin.cons (n := n) (1 : Real) x ∈ K} := by
  classical
  let S : Set (Fin (n + 1) → Real) :=
    {z : Fin (n + 1) → Real | ∃ x ∈ C, z = Fin.cons (n := n) (1 : Real) x}
  let K : Set (Fin (n + 1) → Real) :=
    {y : Fin (n + 1) → Real |
      ∃ m : Nat, ∃ x : Fin (m + 1) → Fin (n + 1) → Real, ∃ w : Fin (m + 1) → Real,
        (∀ i, x i ∈ S) ∧ (∀ i, 0 < w i) ∧ y = ∑ i, w i • x i}
  have hKdata :
      IsConvexCone (n + 1) K ∧ S ⊆ K ∧
        ∀ K' : Set (Fin (n + 1) → Real), IsConvexCone (n + 1) K' → S ⊆ K' → K ⊆ K' := by
    simpa [K, S] using (positiveLinearCombinationCone_isSmallest (n := n + 1) S)
  refine ⟨K, hKdata.1, ?_⟩
  ext y
  constructor
  · intro hyC
    have hyS :
        Fin.cons (n := n) (α := fun _ : Fin (n + 1) => Real) (1 : Real) y ∈ S := ⟨y, hyC, rfl⟩
    exact hKdata.2.1 hyS
  · intro hyK
    have hyK' :
        ∃ m : Nat, ∃ x : Fin (m + 1) → Fin (n + 1) → Real, ∃ w : Fin (m + 1) → Real,
          (∀ i, x i ∈ S) ∧ (∀ i, 0 < w i) ∧
            Fin.cons (n := n) (α := fun _ : Fin (n + 1) => Real) (1 : Real) y =
              ∑ i, w i • x i := by
      simpa [K] using hyK
    rcases hyK' with ⟨m, x, w, hxS, hwpos, hsum⟩
    have hxrepr :
        ∀ i : Fin (m + 1),
          ∃ xi : Fin n → Real, xi ∈ C ∧
            x i = Fin.cons (n := n) (α := fun _ : Fin (n + 1) => Real) (1 : Real) xi := by
      intro i
      rcases hxS i with ⟨xi, hxiC, hxi⟩
      exact ⟨xi, hxiC, hxi⟩
    choose xC hxC hxEq using hxrepr
    have hsum' :
        Fin.cons (n := n) (α := fun _ : Fin (n + 1) => Real) (1 : Real) y =
          ∑ i : Fin (m + 1),
            w i •
              (Fin.cons (n := n) (α := fun _ : Fin (n + 1) => Real) (1 : Real) (xC i)) := by
      simpa [hxEq] using hsum
    have hwsum : (∑ i : Fin (m + 1), w i) = 1 :=
      convexConeSection_sum_weights_eq_one_of_cons_eq (n := n) (m := m) (y := y) (x := xC)
        (w := w) hsum'
    have hy_eq : y = ∑ i : Fin (m + 1), w i • xC i :=
      convexConeSection_tail_eq_sum_smul_of_cons_eq (n := n) (m := m) (y := y) (x := xC)
        (w := w) hsum'
    have hy_mem :
        (∑ i : Fin (m + 1), w i • xC i) ∈ C := by
      refine hC.sum_mem ?_ ?_ ?_
      · intro i hi
        exact le_of_lt (hwpos i)
      · simpa using hwsum
      · intro i hi
        exact hxC i
    simpa [hy_eq] using hy_mem
