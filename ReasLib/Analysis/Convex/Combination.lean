/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yuhao Jiang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Geometry.Convex.ConvexSpace.Module
public import ReasLib.Analysis.Convex.FiniteCombination
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Convex combinations and convex hulls

Simplex weights describe indexed convex combinations, with strict
combinations requiring positive weight at every index. The module relates
these weights to finite sums and bounds the value of a convex function at a
combination by the largest value on the contributing points. It also
characterizes convexity and hull membership by finite combinations and
expresses the convex hull of a union through finite weighted Minkowski sums.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 2.
* Yurii Nesterov, *Lectures on Convex Optimization* (2nd ed., 2018), Chapter 3.
-/

public section

open scoped BigOperators

universe u v w

namespace StdSimplex

variable {R : Type u} [PartialOrder R] [Semiring R] [IsStrictOrderedRing R]

/-- A simplex weight vector is strict when every coefficient is strictly positive. -/
@[expose] def IsStrict {ι : Type*} (w : Convexity.StdSimplex R ι) : Prop :=
  ∀ i, 0 < w.weights i

/-- The subtype of simplex weight vectors with strictly positive coefficients at every index. -/
abbrev Strict (R : Type u) [PartialOrder R] [Semiring R] [IsStrictOrderedRing R] (ι : Type*) :=
  {w : Convexity.StdSimplex R ι // IsStrict w}

/-- A strict simplex has a finite index type because every index lies in its finite support. -/
theorem Strict.finite {ι : Type*} (w : Strict R ι) : Finite ι := by
  classical
  let f : ι ↪ {i // i ∈ w.1.weights.support} :=
    ⟨fun i ↦ ⟨i, by
        rw [Finsupp.mem_support_iff]
        exact ne_of_gt (w.2 i)⟩,
      fun _ _ h ↦ Subtype.mk.inj h⟩
  exact Finite.of_injective f f.injective

end StdSimplex

namespace Convexity

section ConvexSpace

variable (R : Type u) [PartialOrder R] [Semiring R] [IsStrictOrderedRing R]
variable {ι : Type v} {E : Type w} [space : ConvexSpace R E]

/-- A point is a convex combination of an indexed family when it equals the combination
obtained by pushing a finitely supported simplex of weights forward along that family. -/
@[expose] def IsConvexCombination (points : ι → E) (x : E) : Prop :=
  ∃ w : StdSimplex R ι, x = ConvexSpace.sConvexComb (w.map points)

/-- A point is a strict convex combination of an indexed family when it is the convex
combination obtained by pushing forward a simplex with positive weight at every index. -/
@[expose] def IsStrictConvexCombination (points : ι → E) (x : E) : Prop :=
  ∃ w : _root_.StdSimplex.Strict R ι, x = ConvexSpace.sConvexComb (w.1.map points)

/-- A strict convex combination is an ordinary convex combination of the same family. -/
theorem IsStrictConvexCombination.isConvexCombination {points : ι → E} {x : E}
    (h : IsStrictConvexCombination R points x) : IsConvexCombination R points x := by
  rcases h with ⟨w, hw⟩
  exact ⟨w.1, hw⟩

end ConvexSpace

section Module

variable (R : Type u) [PartialOrder R] [Ring R] [IsStrictOrderedRing R]
variable {ι : Type v} [Fintype ι]
variable {E : Type w} [AddCommGroup E] [Module R E]

/-- In the convex space induced by a module, the convex combination of a finite indexed
family is the weighted sum with the simplex coefficients. -/
theorem StdSimplex.sConvexComb_map_eq_sum (w : StdSimplex R ι) (points : ι → E) :
    @ConvexSpace.sConvexComb R E _ _ _ ConvexSpace.ofModule (w.map points) =
      ∑ i, w.weights i • points i := by
  change (w.weights.mapDomain points).sum (fun p r ↦ r • p) = _
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ add_smul _ _ _)]
  exact Finsupp.sum_fintype w.weights (fun i r ↦ r • points i) (fun _ ↦ by simp)

/-- In the convex space induced by a module, a point is a convex combination of a finite
indexed family exactly when it is a weighted sum with nonnegative coefficients totaling one. -/
theorem IsConvexCombination.iff_exists_coefficients (points : ι → E) (x : E) :
    IsConvexCombination R (space := ConvexSpace.ofModule) points x ↔
      ∃ α : ι → R, (∀ i, 0 ≤ α i) ∧ (∑ i, α i) = 1 ∧ x = ∑ i, α i • points i := by
  unfold IsConvexCombination
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w.weights, w.nonneg, by simpa [Finsupp.sum_fintype] using w.total,
      by simpa only [StdSimplex.sConvexComb_map_eq_sum R w points] using hw⟩
  · rintro ⟨α, hαnonneg, hαsum, rfl⟩
    let w : StdSimplex R ι :=
      ⟨Finsupp.equivFunOnFinite.symm α,
        fun i ↦ by simpa using hαnonneg i,
        (Finsupp.equivFunOnFinite_symm_sum α).trans hαsum⟩
    refine ⟨w, ?_⟩
    simpa [w] using (StdSimplex.sConvexComb_map_eq_sum R w points).symm

-- The simplex gives normalization and positivity. Conversely, the coefficient function
-- on a finite type gives a finitely supported weight vector via Finsupp.equivFunOnFinite.
/-- In the convex space induced by a module, a point is a strict convex combination of a
finite indexed family exactly when it is a weighted sum with positive coefficients totaling one. -/
theorem IsStrictConvexCombination.iff_exists_coefficients (points : ι → E) (x : E) :
    IsStrictConvexCombination R (space := ConvexSpace.ofModule) points x ↔
      ∃ α : ι → R, (∀ i, 0 < α i) ∧ (∑ i, α i) = 1 ∧ x = ∑ i, α i • points i := by
  unfold IsStrictConvexCombination
  constructor
  · rintro ⟨w, hwx⟩
    refine ⟨w.1.weights, w.2, ?_, ?_⟩
    · simpa [Finsupp.sum_fintype] using w.1.total
    · exact hwx.trans (StdSimplex.sConvexComb_map_eq_sum R w.1 points)
  · rintro ⟨α, hα_pos, hα_sum, rfl⟩
    let w : _root_.StdSimplex.Strict R ι :=
      ⟨⟨Finsupp.equivFunOnFinite.symm α,
          fun i ↦ by simpa using (hα_pos i).le,
          (Finsupp.equivFunOnFinite_symm_sum α).trans hα_sum⟩,
        hα_pos⟩
    refine ⟨w, ?_⟩
    simpa [w] using (StdSimplex.sConvexComb_map_eq_sum R w.1 points).symm

end Module

end Convexity

/-- An indexed convex combination has a nonempty index type, because its simplex weights
sum to one. -/
theorem Convexity.IsConvexCombination.nonempty
    {𝕜 : Type*} [PartialOrder 𝕜] [Semiring 𝕜] [IsStrictOrderedRing 𝕜]
    {ι E : Type*} [space : Convexity.ConvexSpace 𝕜 E] {points : ι → E} {x : E}
    (hx : Convexity.IsConvexCombination 𝕜 points x) : Nonempty ι := by
  obtain ⟨w, _⟩ := hx
  exact w.nonempty

section MaximumPrinciple

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
variable {ι E β : Type*} [AddCommGroup E] [Module 𝕜 E]
variable [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
  [Module 𝕜 β] [IsStrictOrderedModule 𝕜 β]

/-- A convex combination in the convex space induced by a module belongs to the convex hull
of the range of the indexed family. The simplex weights express the point as a center of
mass on their finite support. -/
theorem Convexity.IsConvexCombination.mem_convexHull {points : ι → E} {x : E}
    (hx : Convexity.IsConvexCombination 𝕜 (space := Convexity.ConvexSpace.ofModule) points x) :
    x ∈ convexHull 𝕜 (Set.range points) := by
  rcases hx with ⟨w, rfl⟩
  have hsum : ∑ i ∈ w.weights.support, w.weights i = 1 := w.total
  have hcomb :
      @Convexity.ConvexSpace.sConvexComb 𝕜 E _ _ _ Convexity.ConvexSpace.ofModule (w.map points) =
        w.weights.support.centerMass w.weights points := by
    change (w.weights.mapDomain points).sum (fun p r ↦ r • p) = _
    rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ add_smul _ _ _)]
    rw [Finset.centerMass, hsum, inv_one, one_smul]
    rfl
  rw [hcomb]
  exact w.weights.support.centerMass_mem_convexHull
    (fun i _ ↦ w.nonneg i) (hsum.symm ▸ zero_lt_one) (fun i _ ↦ ⟨i, rfl⟩)

/-- At a convex combination of a family whose range lies in `C`, a convex function on
`C` takes a value bounded above by its value at some member of the family. -/
theorem ConvexOn.exists_ge_of_isConvexCombination
    {C : Set E} {f : E → β} (hf : ConvexOn 𝕜 C f) {points : ι → E} {x : E}
    (hx : Convexity.IsConvexCombination 𝕜 (space := Convexity.ConvexSpace.ofModule) points x)
    (hpoints : Set.range points ⊆ C) : ∃ i, f x ≤ f (points i) := by
  obtain ⟨y, hy, hxy⟩ := hf.exists_ge_of_mem_convexHull hpoints hx.mem_convexHull
  rcases hy with ⟨i, rfl⟩
  exact ⟨i, hxy⟩

/-- At a convex combination of a finite family contained in `C`, a convex function on
`C` takes a value bounded above by its maximum over the family. -/
theorem ConvexOn.le_sup_of_isConvexCombination
    [Fintype ι] {C : Set E} {f : E → β} (hf : ConvexOn 𝕜 C f) {points : ι → E} {x : E}
    (hx : Convexity.IsConvexCombination 𝕜 (space := Convexity.ConvexSpace.ofModule) points x)
    (hpoints : ∀ i, points i ∈ C) :
    f x ≤ Finset.univ.sup'
      (Finset.univ_nonempty_iff.mpr (hx.nonempty (space := Convexity.ConvexSpace.ofModule)))
      (fun i ↦ f (points i)) := by
  obtain ⟨i, hi_le⟩ := hf.exists_ge_of_isConvexCombination hx <| by
    rintro _ ⟨j, rfl⟩
    exact hpoints j
  exact hi_le.trans <| Finset.le_sup' (fun j ↦ f (points j)) (Finset.mem_univ i)

/-- A finite coefficient family with total mass `1` has nonempty nonzero support. -/
theorem Finset.univ_filter_ne_zero_nonempty_of_sum_eq_one [Fintype ι]
    (α : ι → 𝕜) (hαsum : ∑ i, α i = 1) :
    (Finset.univ.filter fun i ↦ α i ≠ 0).Nonempty := by
  apply Finset.nonempty_of_sum_ne_zero (f := α)
  rw [Finset.sum_filter_ne_zero, hαsum]
  exact one_ne_zero

/-- For nonnegative coefficients summing to one, the value of a convex function on `C`
at the weighted sum is bounded above by its maximum over the nonzero-weight support.
Only points in that support need to lie in `C`. -/
theorem ConvexOn.le_sup_filter_ne_zero_of_sum_eq_one
    [Fintype ι] {C : Set E} {f : E → β} {points : ι → E}
    (hf : ConvexOn 𝕜 C f) (α : ι → 𝕜) (hαnonneg : ∀ i, 0 ≤ α i)
    (hαsum : ∑ i, α i = 1) (hpoints : ∀ i, α i ≠ 0 → points i ∈ C) :
    f (∑ i, α i • points i) ≤
      (Finset.univ.filter fun i ↦ α i ≠ 0).sup'
        (Finset.univ_filter_ne_zero_nonempty_of_sum_eq_one α hαsum)
        (fun i ↦ f (points i)) := by
  let s := Finset.univ.filter fun i ↦ α i ≠ 0
  have hsum : ∑ i ∈ s, α i = 1 := (Finset.sum_filter_ne_zero _).trans hαsum
  have hcenter : s.centerMass α points = ∑ i, α i • points i := by
    rw [Finset.centerMass, hsum, inv_one, one_smul]
    exact Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ by
      have hzero : α i = 0 := by
        by_contra hne
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      rw [hzero, zero_smul]
  obtain ⟨i, hi, hle⟩ := hf.exists_ge_of_centerMass
    (t := s) (fun i _ ↦ hαnonneg i) (hsum.symm ▸ zero_lt_one)
    (fun i hi ↦ hpoints i (Finset.mem_filter.mp hi).2)
  rw [hcenter] at hle
  exact hle.trans (Finset.le_sup' (fun j ↦ f (points j)) hi)

end MaximumPrinciple

/-- A vector sum `λ₁ x₁ + ⋯ + λₘ xₘ` is called a convex combination of
`x₁, ..., xₘ` if `λ i ≥ 0` for all `i` and `λ₁ + ⋯ + λₘ = 1`. -/
@[expose] def IsConvexCombination (n m : Nat) (x : Fin m → Fin n → Real) (y : Fin n → Real) : Prop :=
  ∃ w : Fin m → Real, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = (1 : Real)) ∧ y = ∑ i, w i • x i

/-- Explicit coordinate weights describe the convex combination in the real module convex space. -/
theorem isConvexCombination_iff_module (n m : Nat) (x : Fin m → Fin n → ℝ) (y : Fin n → ℝ) :
    IsConvexCombination n m x y ↔
      Convexity.IsConvexCombination ℝ (space := Convexity.ConvexSpace.ofModule) x y :=
  (Convexity.IsConvexCombination.iff_exists_coefficients ℝ x y).symm

/-- A convex set contains all finite convex combinations of its elements. -/
private lemma convex_mem_of_isConvexCombination (n : Nat) (C : Set (Fin n → Real)) :
    Convex Real C →
      ∀ m (x : Fin m → Fin n → Real) (y : Fin n → Real),
        (∀ i, x i ∈ C) →
        IsConvexCombination n m x y →
        y ∈ C := by
  intro hC m x y hx hy
  rcases hy with ⟨w, hw_nonneg, hw_sum, rfl⟩
  have hw_nonneg' : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ w i := by
    intro i hi
    exact hw_nonneg i
  have hx' : ∀ i ∈ (Finset.univ : Finset (Fin m)), x i ∈ C := by
    intro i hi
    exact hx i
  have hw_sum' : ∑ i ∈ (Finset.univ : Finset (Fin m)), w i = (1 : Real) := by
    simpa using hw_sum
  simpa using
    (Convex.sum_mem (s:=C) (t:=Finset.univ) (w:=w) (z:=x) hC hw_nonneg' hw_sum' hx')

/-- A two-point convex combination is an `IsConvexCombination`. -/
lemma isConvexCombination_two (n : Nat) (x y : Fin n → Real) (a b : Real) :
    0 ≤ a → 0 ≤ b → a + b = 1 →
    IsConvexCombination n 2 (fun i : Fin 2 => if i = 0 then x else y) (a • x + b • y) := by
  intro ha hb hab
  refine ⟨fun i : Fin 2 => if i = 0 then a else b, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [ha, hb]
  · simpa [Fin.sum_univ_two] using hab
  · simp [Fin.sum_univ_two]

/-- If a set contains all finite convex combinations of its elements, then it is convex. -/
private lemma convex_of_contains_convexCombinations (n : Nat) (C : Set (Fin n → Real)) :
    (∀ m (x : Fin m → Fin n → Real) (y : Fin n → Real),
        (∀ i, x i ∈ C) →
        IsConvexCombination n m x y →
        y ∈ C) →
    Convex Real C := by
  intro hcomb x hx y hy a b ha hb hab
  have hx' : ∀ i : Fin 2, (fun i : Fin 2 => if i = 0 then x else y) i ∈ C := by
    intro i
    fin_cases i <;> simp [hx, hy]
  have hcomb' :=
    hcomb 2 (fun i : Fin 2 => if i = 0 then x else y) (a • x + b • y) hx'
  exact hcomb' (isConvexCombination_two n x y a b ha hb hab)

/-- A subset of `Real^n` is convex if and only if it contains all the
convex combinations of its elements. -/
theorem convex_iff_contains_convex_combinations (n : Nat) (C : Set (Fin n → Real)) :
    Convex Real C ↔
      ∀ m (x : Fin m → Fin n → Real) (y : Fin n → Real),
        (∀ i, x i ∈ C) →
        IsConvexCombination n m x y →
        y ∈ C := by
  constructor
  · intro hC
    exact convex_mem_of_isConvexCombination n C hC
  · intro hcomb
    exact convex_of_contains_convexCombinations n C hcomb

/-- Convert a `Fintype`-indexed convex combination into a `Fin m`-indexed one. -/
private lemma exists_fin_convexCombination_of_exists_fintype (n : Nat) (S : Set (Fin n → Real))
    (y : Fin n → Real) :
    (∃ (ι : Type) (_ : Fintype ι) (w : ι → Real) (z : ι → Fin n → Real),
        (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, z i ∈ S) ∧ ∑ i, w i • z i = y) →
    ∃ m : Nat, ∃ x : Fin m → Fin n → Real,
      (∀ i, x i ∈ S) ∧ IsConvexCombination n m x y := by
  classical
  rintro ⟨ι, _inst, w, z, hw0, hw1, hz, hsum⟩
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  refine ⟨Fintype.card ι, z ∘ e.symm, ?_, ?_⟩
  · intro i
    simpa using hz (e.symm i)
  · refine ⟨fun i => w (e.symm i), ?_, ?_, ?_⟩
    · intro i
      exact hw0 (e.symm i)
    · have hsum : ∑ i, w (e.symm i) = ∑ i, w i := by
        simpa using (Equiv.sum_comp e.symm (fun i => w i))
      simpa [hsum] using hw1
    · have hsum' :
          ∑ i, w (e.symm i) • z (e.symm i) = ∑ i, w i • z i := by
        simpa using (Equiv.sum_comp e.symm (fun i => w i • z i))
      calc
        y = ∑ i, w i • z i := by simpa using hsum.symm
        _ = ∑ i, w (e.symm i) • z (e.symm i) := by simpa using hsum'.symm

/-- Characterize membership in the convex hull via `IsConvexCombination`. -/
lemma mem_convexHull_iff_exists_fin_isConvexCombination (n : Nat) (S : Set (Fin n → Real))
    (y : Fin n → Real) :
    y ∈ convexHull Real S ↔
      ∃ m : Nat, ∃ x : Fin m → Fin n → Real,
        (∀ i, x i ∈ S) ∧ IsConvexCombination n m x y := by
  rw [ReasLib.Analysis.Convex.mem_convexHull_iff_exists_fin]
  constructor
  · rintro ⟨m, x, w, hx, hw, hsum, hy⟩
    exact ⟨m, x, hx, w, hw, hsum, hy.symm⟩
  · rintro ⟨m, x, hx, w, hw, hsum, hy⟩
    exact ⟨m, x, w, hx, hw, hsum, hy.symm⟩

/-- For any `S ⊆ Real^n`, `conv S` consists of all the convex combinations
of the elements of `S`. -/
theorem convexHull_eq_setOf_convexCombination (n : Nat) (S : Set (Fin n → Real)) :
    convexHull Real S =
      {y : Fin n → Real |
        ∃ m : Nat, ∃ x : Fin m → Fin n → Real,
          (∀ i, x i ∈ S) ∧ IsConvexCombination n m x y} := by
  ext y
  constructor
  · intro hy
    exact (mem_convexHull_iff_exists_fin_isConvexCombination n S y).1 hy
  · intro hy
    exact (mem_convexHull_iff_exists_fin_isConvexCombination n S y).2 hy

/-- Choose indices witnessing membership in `Set.range`. -/
private lemma range_choice_index {n m k : Nat} (b : Fin (m + 1) → Fin n → Real)
    {x : Fin k → Fin n → Real} (hx : ∀ i, x i ∈ Set.range b) :
    ∃ f : Fin k → Fin (m + 1), ∀ i, x i = b (f i) := by
  have h : ∀ i, ∃ j, x i = b j := by
    intro i
    obtain ⟨j, hj⟩ := hx i
    exact ⟨j, hj.symm⟩
  exact Classical.axiomOfChoice h

/-- Summing weights over fibers preserves nonnegativity and total weight. -/
private lemma weights_fiber_sum_eq {k m : Nat} (f : Fin k → Fin (m + 1)) (w : Fin k → Real)
    (hw : ∀ i, 0 ≤ w i) :
    (∀ j, 0 ≤ ∑ i, if f i = j then w i else 0) ∧
      (∑ j, ∑ i, if f i = j then w i else 0) = ∑ i, w i := by
  classical
  have hw0 : ∀ j, 0 ≤ ∑ i, if f i = j then w i else 0 := by
    intro j
    have hnonneg :
        ∀ i ∈ (Finset.univ : Finset (Fin k)), 0 ≤ (if f i = j then w i else 0) := by
      intro i hi
      by_cases hfj : f i = j
      · simp [hfj, hw i]
      · simp [hfj]
    simpa using (Finset.sum_nonneg hnonneg)
  have hsum : (∑ j, ∑ i, if f i = j then w i else 0) = ∑ i, w i := by
    calc
      Finset.univ.sum (fun j => Finset.univ.sum fun i => if f i = j then w i else 0)
          = Finset.univ.sum (fun i => Finset.univ.sum fun j => if f i = j then w i else 0) := by
            simpa using
              (Finset.sum_comm (s := (Finset.univ : Finset (Fin (m + 1))))
                (t := (Finset.univ : Finset (Fin k)))
                (f := fun j i => if f i = j then w i else 0))
      _ = Finset.univ.sum (fun i => w i) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        simp
  exact ⟨hw0, hsum⟩

/-- Summing weights over fibers preserves the weighted sum. -/
private lemma weighted_sum_fiber_eq {n m k : Nat} (b : Fin (m + 1) → Fin n → Real)
    (f : Fin k → Fin (m + 1)) (w : Fin k → Real) (x : Fin k → Fin n → Real)
    (hx : ∀ i, x i = b (f i)) :
    ∑ j, (∑ i, if f i = j then w i else 0) • b j = ∑ i, w i • x i := by
  classical
  have hsmul :
      (∑ j, (∑ i, if f i = j then w i else 0) • b j) =
        ∑ j, ∑ i, (if f i = j then w i else 0) • b j := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    simpa using
      (Finset.sum_smul (s := Finset.univ)
        (f := fun i => if f i = j then w i else 0) (x := b j))
  calc
    ∑ j, (∑ i, if f i = j then w i else 0) • b j
        = ∑ j, ∑ i, (if f i = j then w i else 0) • b j := hsmul
    _ = ∑ i, ∑ j, (if f i = j then w i else 0) • b j := by
          simpa using
            (Finset.sum_comm (s := (Finset.univ : Finset (Fin (m + 1))))
              (t := (Finset.univ : Finset (Fin k)))
              (f := fun j i => (if f i = j then w i else 0) • b j))
    _ = ∑ i, w i • b (f i) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          have hrewrite :
              (∑ j, (if f i = j then w i else 0) • b j) =
                ∑ j, (if f i = j then w i • b j else 0) := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            by_cases hfj : f i = j
            · simp [hfj]
            · simp [hfj]
          have hsum_ite :
              (∑ j, if f i = j then w i • b j else 0) = w i • b (f i) := by
            simp
          calc
            ∑ j, (if f i = j then w i else 0) • b j
                = ∑ j, if f i = j then w i • b j else 0 := hrewrite
            _ = w i • b (f i) := hsum_ite
    _ = ∑ i, w i • x i := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          simp [hx i]

/-- The convex hull of a finite subset `{b_0, ..., b_m}` of `Real^n`
consists of all vectors of the form `λ_0 b_0 + ⋯ + λ_m b_m` with `λ_i ≥ 0` and
`λ_0 + ⋯ + λ_m = 1`. -/
theorem convexHull_range_eq_setOf_weighted_sum (n m : Nat)
    (b : Fin (m + 1) → Fin n → Real) :
    convexHull Real (Set.range b) =
      {y : Fin n → Real |
        ∃ w : Fin (m + 1) → Real, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = (1 : Real)) ∧
          y = ∑ i, w i • b i} := by
  ext y
  constructor
  · intro hy
    have hy' :
        ∃ k : Nat, ∃ x : Fin k → Fin n → Real,
          (∀ i, x i ∈ Set.range b) ∧ IsConvexCombination n k x y := by
      simpa [convexHull_eq_setOf_convexCombination] using hy
    rcases hy' with ⟨k, x, hx, hcomb⟩
    rcases hcomb with ⟨w, hw0, hw1, hyw⟩
    rcases range_choice_index (b:=b) (x:=x) hx with ⟨f, hf⟩
    let w' : Fin (m + 1) → Real := fun j => ∑ i, if f i = j then w i else 0
    have hweights := weights_fiber_sum_eq (f:=f) (w:=w) hw0
    refine ⟨w', ?_, ?_, ?_⟩
    · simpa [w'] using hweights.1
    · calc
        ∑ j, w' j = ∑ i, w i := by simpa [w'] using hweights.2
        _ = 1 := hw1
    · have hsum :
          ∑ j, w' j • b j = ∑ i, w i • x i := by
        simpa [w'] using
          (weighted_sum_fiber_eq (b:=b) (f:=f) (w:=w) (x:=x) (hx:=hf))
      calc
        y = ∑ i, w i • x i := by simpa using hyw
        _ = ∑ j, w' j • b j := by simpa using hsum.symm
  · rintro ⟨w, hw0, hw1, hy⟩
    exact weighted_sum_mem_convexHull_range w hw0 hw1 hy

open scoped Pointwise

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
/-- A set is the convex combination of a finite family of sets with weights `w` when it equals their weighted Minkowski sum, all weights are nonnegative, and their sum is one. -/
def IsConvexCombinationSet {m : ℕ} (C : Set E)
    (C' : Fin m → Set E) (w : Fin m → Real) : Prop :=
  C = ∑ i, w i • C' i ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = (1 : Real)

/-- The set-combination predicate is exactly equality to the weighted Minkowski sum,
nonnegativity of the weights, and normalization of their sum. -/
theorem isConvexCombinationSet_iff {m : ℕ} (C : Set E)
    (C' : Fin m → Set E) (w : Fin m → ℝ) :
    IsConvexCombinationSet C C' w ↔
      C = ∑ i, w i • C' i ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 := Iff.rfl

/-- Membership in a finite Minkowski sum of scaled sets is equivalent to a pointwise witness. -/
lemma mem_sum_smul_set_iff_exists_points {m : ℕ} (C : Fin m → Set E)
    (w : Fin m → Real) (x : E) :
    x ∈ ∑ i, w i • C i ↔
      ∃ z : Fin m → E, (∀ i, z i ∈ C i) ∧ x = ∑ i, w i • z i := by
  classical
  have h :
      ∀ (s : Finset (Fin m)) (x : E),
        x ∈ Finset.sum s (fun i => w i • C i) ↔
          ∃ z : Fin m → E,
            (∀ i ∈ s, z i ∈ C i) ∧ x = Finset.sum s (fun i => w i • z i) := by
    intro s
    refine Finset.induction_on s ?h0 ?hstep
    · intro x
      constructor
      · intro hx
        have hx0 : x = 0 := by simpa using hx
        refine ⟨fun _ => 0, ?_, ?_⟩
        · intro i hi
          cases hi
        · simp [hx0]
      · rintro ⟨z, hz, hx⟩
        have hx0 : x = 0 := by simpa using hx
        simp [hx0]
    · intro a s ha hs x
      constructor
      · intro hx
        have hx' :
            x ∈ w a • C a + Finset.sum s (fun i => w i • C i) := by
          simpa [Finset.sum_insert, ha] using hx
        rcases (Set.mem_add).1 hx' with ⟨x1, hx1, x2, hx2, rfl⟩
        rcases (Set.mem_smul_set.mp hx1) with ⟨y1, hy1, rfl⟩
        rcases (hs x2).1 hx2 with ⟨z, hz, hsum⟩
        let z' : Fin m → E := fun i => if i = a then y1 else z i
        refine ⟨z', ?_, ?_⟩
        · intro i hi
          by_cases hia : i = a
          · subst hia
            simpa [z'] using hy1
          · have hi' : i ∈ s := by
              rcases (Finset.mem_insert.mp hi) with hia' | hi'
              · exact (hia hia').elim
              · exact hi'
            have hz' : z i ∈ C i := hz i hi'
            simpa [z', hia] using hz'
        · have hsum' :
            Finset.sum s (fun i => w i • z' i) =
              Finset.sum s (fun i => w i • z i) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            have hia : i ≠ a := by
              intro hia'
              exact ha (hia' ▸ hi)
            simp [z', hia]
          calc
            w a • y1 + x2 = w a • z' a + Finset.sum s (fun i => w i • z i) := by
              simp [z', hsum]
            _ = w a • z' a + Finset.sum s (fun i => w i • z' i) := by
              simp [hsum']
            _ = Finset.sum (insert a s) (fun i => w i • z' i) := by
              simp [Finset.sum_insert, ha]
      · rintro ⟨z, hz, hx⟩
        have hz_s : ∀ i ∈ s, z i ∈ C i := by
          intro i hi
          exact hz i (by simp [hi])
        have hx2 :
            Finset.sum s (fun i => w i • z i) ∈
              Finset.sum s (fun i => w i • C i) := by
          exact (hs (Finset.sum s (fun i => w i • z i))).2 ⟨z, hz_s, rfl⟩
        have hx1 : w a • z a ∈ w a • C a := by
          exact Set.smul_mem_smul_set (a := w a) (s := C a) (hz a (by simp))
        have hxsum : x = w a • z a + Finset.sum s (fun i => w i • z i) := by
          calc
            x = Finset.sum (insert a s) (fun i => w i • z i) := hx
            _ = w a • z a + Finset.sum s (fun i => w i • z i) := by
              simp [Finset.sum_insert, ha]
        have hxmem :
            x ∈ w a • C a + Finset.sum s (fun i => w i • C i) := by
          refine (Set.mem_add).2 ?_
          refine ⟨w a • z a, hx1, Finset.sum s (fun i => w i • z i), hx2, ?_⟩
          exact hxsum.symm
        simpa [Finset.sum_insert, ha] using hxmem
  simpa using (h (Finset.univ : Finset (Fin m)) x)

end

section
variable {E : Type*}

/-- Choose indices witnessing membership in a union of sets. -/
private lemma choose_index_family_of_mem_iUnion {m : ℕ} {I : Type*} {C : I → Set E}
    {x : Fin m → E} (hx : ∀ i, x i ∈ ⋃ j, C j) :
    ∃ f : Fin m → I, ∀ i, x i ∈ C (f i) := by
  classical
  refine ⟨fun i => Classical.choose (Set.mem_iUnion.1 (hx i)), ?_⟩
  intro i
  have h := Classical.choose_spec (Set.mem_iUnion.1 (hx i))
  simpa using h

end

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- For a family of nonempty convex sets, the convex hull of its union consists
of all points in finite Minkowski combinations of family members with nonnegative
weights summing to one; the finite indexing may repeat family members. -/
theorem convexHull_iUnion_eq_finite_convexCombinations {I : Type*}
    (C : I → Set E) (_hCne : ∀ i, (C i).Nonempty) (_hCconv : ∀ i, Convex ℝ (C i)) :
    convexHull ℝ (⋃ i, C i) =
      {x : E | ∃ m : ℕ, ∃ f : Fin m → I, ∃ w : Fin m → ℝ,
        (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ x ∈ ∑ i, w i • C (f i)} := by
  classical
  ext x
  constructor
  · intro hx
    rcases ReasLib.Analysis.Convex.mem_convexHull_iff_exists_fin.mp hx with
      ⟨m, y, w, hyS, hw0, hw1, hxsum⟩
    obtain ⟨f, hf⟩ := choose_index_family_of_mem_iUnion hyS
    exact ⟨m, f, w, hw0, hw1,
      (mem_sum_smul_set_iff_exists_points (fun i => C (f i)) w x).mpr
        ⟨y, hf, hxsum.symm⟩⟩
  · rintro ⟨m, f, w, hw0, hw1, hxmem⟩
    rcases (mem_sum_smul_set_iff_exists_points (fun i => C (f i)) w x).mp hxmem with
      ⟨y, hyC, hxsum⟩
    exact ReasLib.Analysis.Convex.mem_convexHull_iff_exists_fin.mpr
      ⟨m, y, w, fun i => Set.mem_iUnion.mpr ⟨f i, hyC i⟩, hw0, hw1, hxsum.symm⟩
end

/-- If `w` are nonnegative and sum to `1`, then `∑ i, w i • x i` is a convex combination
in the sense of `IsConvexCombination`. -/
theorem isConvexCombination_of_isConvexWeights (n m : Nat) (x : Fin m → Fin n → Real)
    (w : Fin m → Real) (hw : w ∈ stdSimplex ℝ (Fin m)) :
    IsConvexCombination n m x (∑ i, w i • x i) := by
  exact ⟨w, hw.1, hw.2, rfl⟩

/-- Convex weights force at least one summand. -/
lemma one_le_of_IsConvexWeights {m : Nat} {w : Fin m → Real} (hw : w ∈ stdSimplex ℝ (Fin m)) :
    1 ≤ m := by
  cases m with
  | zero => simp [stdSimplex_of_isEmpty_index] at hw
  | succ m => exact Nat.succ_le_succ (Nat.zero_le m)
