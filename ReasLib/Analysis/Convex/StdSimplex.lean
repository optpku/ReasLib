/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.Tactic.Linarith
public import ReasLib.Analysis.Convex.NormalCone
public import ReasLib.Analysis.Convex.ConstrainedOptimality
public import ReasLib.Analysis.Convex.StandardSimplex

/-!
# Optimality on the standard simplex

The normal cone to the standard simplex is described in coordinates by a
scalar multiplier. With the sign convention for a minimizing subgradient,
its coordinates equal the multiplier on the positive support and are at
least the multiplier at zero coordinates. Under a relative interior
qualification, a feasible point minimizes a proper convex function exactly
when it admits a subgradient satisfying this condition.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 3.
-/

@[expose] public section

open scoped BigOperators

-- Proof sketch: unfold `stdSimplex`; its defining predicate is exactly the conjunction of
-- coordinatewise nonnegativity and the condition that the finite sum of the coordinates is `1`.
/-- Membership in the unit simplex means coordinatewise nonnegativity and coordinate sum `1`. -/
theorem mem_unitSimplex_iff (n : ℕ) {x : Fin n → ℝ} :
    x ∈ standardSimplex ℝ (Fin n) ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 := by
  rfl

variable {n : ℕ}
variable {xStar g : Fin n → ℝ}

/-- A scalar is a simplex multiplier when the coordinate vector equals it on the positive
support of the point and is bounded below by it at every zero coordinate. -/
def IsStdSimplexMultiplier
    (xStar g : Fin n → ℝ) (μ : ℝ) : Prop :=
  (∀ i : Fin n, 0 < xStar i → g i = μ) ∧
    ∀ i : Fin n, xStar i = 0 → μ ≤ g i

namespace IsStdSimplexMultiplier

/-- At a positive coordinate, the coordinate vector equals its simplex multiplier. -/
lemma eq_of_pos {μ : ℝ} (h : IsStdSimplexMultiplier xStar g μ) (i : Fin n)
    (hi : 0 < xStar i) :
    g i = μ :=
  h.1 i hi

/-- At a zero coordinate, a simplex multiplier is at most the coordinate vector. -/
lemma le_of_eq_zero {μ : ℝ} (h : IsStdSimplexMultiplier xStar g μ) (i : Fin n)
    (hi : xStar i = 0) :
    μ ≤ g i :=
  h.2 i hi

end IsStdSimplexMultiplier

/-- The negative dot-product functional belongs to the normal cone at a feasible simplex point
exactly when the dot product is nonnegative on every feasible displacement. -/
private lemma neg_mem_normal_cone_iff_forall_dotProduct_sub_nonneg
    (hxStar : xStar ∈ (standardSimplex ℝ (Fin n))) :
    -dotProductEquiv ℝ (Fin n) g ∈ N[(standardSimplex ℝ (Fin n))](xStar) ↔
      ∀ x ∈ (standardSimplex ℝ (Fin n)), 0 ≤ dotProduct g (x - xStar) := by
  rw [mem_normal_cone (standardSimplex ℝ (Fin n)) hxStar (-dotProductEquiv ℝ (Fin n) g)]
  constructor
  · intro h x hx
    simpa using h x hx
  · intro h x hx
    simpa using h x hx

/-- A point of the standard simplex has a positive coordinate. -/
lemma exists_pos_of_mem_stdSimplex (hxStar : xStar ∈ (standardSimplex ℝ (Fin n))) :
    ∃ i : Fin n, 0 < xStar i := by
  by_contra hpos
  have hxZero : xStar = 0 := by
    funext i
    exact le_antisymm (le_of_not_gt fun hi ↦ hpos ⟨i, hi⟩) (hxStar.1 i)
  simp [standardSimplex, hxZero] at hxStar

/-- Transferring a nonnegative amount of mass bounded by the donating coordinate preserves
membership in the standard simplex. -/
lemma shiftMass_mem_stdSimplex (hxStar : xStar ∈ (standardSimplex ℝ (Fin n))) (i j : Fin n) {ε : ℝ}
    (hε_nonneg : 0 ≤ ε) (hε_le : ε ≤ xStar i) :
    xStar + ε • (Pi.single j 1 - Pi.single i 1) ∈ (standardSimplex ℝ (Fin n)) := by
  constructor
  · intro k
    by_cases hk : k = i
    · rw [hk]
      by_cases hij : j = i
      · rw [hij]
        simpa [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_apply]
          using hxStar.1 i
      · have hnonneg : 0 ≤ xStar i - ε := sub_nonneg.mpr hε_le
        simpa [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_apply, hk, hij]
          using hnonneg
    · by_cases hk' : k = j
      · rw [hk'] at hk
        have hnonneg : 0 ≤ xStar j + ε := add_nonneg (hxStar.1 j) hε_nonneg
        simpa [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_apply, hk, hk']
          using hnonneg
      · simpa [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_apply, hk, hk']
          using hxStar.1 k
  ·
    simp_rw [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, hxStar.2, ← Finset.mul_sum]
    simp [Finset.sum_sub_distrib]

/-- The dot product of a mass-transfer displacement is the transferred amount times the
difference between the receiving and donating coordinates. -/
private lemma dotProduct_shiftMass_sub (i j : Fin n) (ε : ℝ) :
    dotProduct g ((xStar + ε • (Pi.single j 1 - Pi.single i 1)) - xStar) =
      ε * (g j - g i) := by
  calc
    dotProduct g ((xStar + ε • (Pi.single j 1 - Pi.single i 1)) - xStar)
        = dotProduct g (ε • (Pi.single j 1 - Pi.single i 1)) := by
            simp
    _ = ε * dotProduct g (Pi.single j 1 - Pi.single i 1) := by
          simp [smul_eq_mul]
    _ = ε * (g j - g i) := by
          simp [dotProduct_sub]

/-- At a feasible simplex point, the negative algebraic dot-product functional belongs to the
normal cone if and only if the coordinate vector admits a simplex multiplier. -/
theorem neg_dotProductEquiv_mem_normal_cone_stdSimplex_iff_exists_multiplier
    (hxStar : xStar ∈ (standardSimplex ℝ (Fin n))) :
    -dotProductEquiv ℝ (Fin n) g ∈ N[(standardSimplex ℝ (Fin n))](xStar) ↔
      ∃ μ : ℝ, IsStdSimplexMultiplier xStar g μ := by
  rw [neg_mem_normal_cone_iff_forall_dotProduct_sub_nonneg
    hxStar]
  constructor
  · intro h
    obtain ⟨i0, hi0⟩ := exists_pos_of_mem_stdSimplex hxStar
    have hcompare : ∀ {i j : Fin n}, 0 < xStar i → g i ≤ g j := by
      intro i j hi
      have hshift :
          0 ≤ dotProduct g ((xStar + xStar i • (Pi.single j 1 - Pi.single i 1)) - xStar) := by
        exact h _ (shiftMass_mem_stdSimplex hxStar i j (hxStar.1 i) le_rfl)
      have hscalar : 0 ≤ xStar i * (g j - g i) := by
        simpa [dotProduct_shiftMass_sub i j (xStar i)] using hshift
      nlinarith
    refine ⟨g i0, ?_⟩
    constructor
    · intro i hi
      have hleft : g i0 ≤ g i := hcompare hi0
      have hright : g i ≤ g i0 := hcompare hi
      linarith
    · intro i hi
      exact hcompare hi0
  · rintro ⟨μ, hμ⟩ x hx
    have hcoordLower : ∀ i : Fin n, μ ≤ g i := by
      intro i
      by_cases hi : xStar i = 0
      · exact hμ.le_of_eq_zero i hi
      · have hpos : 0 < xStar i := lt_of_le_of_ne (hxStar.1 i) (Ne.symm hi)
        simp [hμ.eq_of_pos i hpos]
    have hdotLower : μ ≤ dotProduct g x := by
      have hsum : μ * ∑ i, x i ≤ dotProduct g x := by
        calc
          μ * ∑ i, x i = ∑ i, μ * x i := by
            rw [Finset.mul_sum]
          _ ≤ ∑ i, g i * x i := by
            exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hcoordLower i) (hx.1 i)
          _ = dotProduct g x := by
            simp [dotProduct]
      simpa [hx.2] using hsum
    have hdotStar : dotProduct g xStar = μ := by
      have hcoord : ∀ i : Fin n, g i * xStar i = μ * xStar i := by
        intro i
        by_cases hi : xStar i = 0
        · simp [hi]
        · have hpos : 0 < xStar i := lt_of_le_of_ne (hxStar.1 i) (Ne.symm hi)
          rw [hμ.eq_of_pos i hpos]
      calc
        dotProduct g xStar = ∑ i, μ * xStar i := by
          simp [dotProduct, hcoord]
        _ = μ * ∑ i, xStar i := by
          rw [Finset.mul_sum]
        _ = μ := by
          simp [hxStar.2]
    have hle : dotProduct g xStar ≤ dotProduct g x := by
      calc
        dotProduct g xStar = μ := hdotStar
        _ ≤ dotProduct g x := hdotLower
    simpa [dotProduct_sub] using sub_nonneg.mpr hle

/-- At a feasible simplex point, the dot product is nonnegative on every feasible displacement
if and only if the coordinate vector admits a simplex multiplier. -/
theorem dotProduct_sub_nonneg_on_stdSimplex_iff_exists_multiplier
    (hxStar : xStar ∈ (standardSimplex ℝ (Fin n))) :
    (∀ x ∈ (standardSimplex ℝ (Fin n)), 0 ≤ dotProduct g (x - xStar)) ↔
      ∃ μ : ℝ, IsStdSimplexMultiplier xStar g μ := by
  rw [← neg_mem_normal_cone_iff_forall_dotProduct_sub_nonneg
    hxStar]
  exact neg_dotProductEquiv_mem_normal_cone_stdSimplex_iff_exists_multiplier hxStar

/-- Under properness, convexity, and a relative-interior qualification, minimizing an
extended-real function on the standard simplex is equivalent to the existence of a
coordinate subgradient and a scalar simplex multiplier. -/
theorem isMinOn_stdSimplex_iff_exists_subgradient_vector_and_multiplier
    {f : (Fin n → ℝ) → EReal} (hf : IsProperExtendedRealFunction f)
    (hconv : is_convex_function f)
    (hri : (intrinsicInterior ℝ (standardSimplex ℝ (Fin n)) ∩
      intrinsicInterior ℝ (effective_domain f)).Nonempty)
    {xStar : Fin n → ℝ} (hxStar : xStar ∈ standardSimplex ℝ (Fin n)) :
    IsMinOn f (standardSimplex ℝ (Fin n)) xStar ↔
      ∃ g : Fin n → ℝ,
        dotProductEquiv ℝ (Fin n) g ∈ subdifferential f xStar ∧
          ∃ μ : ℝ, IsStdSimplexMultiplier xStar g μ := by
  have hΔ : Convex ℝ (standardSimplex ℝ (Fin n)) := convex_standardSimplex ℝ (Fin n)
  have howner :
      IsMinOn f (standardSimplex ℝ (Fin n)) xStar ↔
        ∃ g' : Module.Dual ℝ (Fin n → ℝ),
          g' ∈ ∂ f(xStar) ∧ -g' ∈ normal_cone (standardSimplex ℝ (Fin n)) xStar :=
    isMinOn_iff_exists_subgradient_neg_mem_normal_cone_of_proper (f := f) hf hconv hΔ
      (by simpa [Set.inter_comm] using hri) hxStar
  constructor
  · intro hxmin
    rcases howner.mp hxmin with ⟨g', hg', hg'normal⟩
    let g : Fin n → ℝ := (dotProductEquiv ℝ (Fin n)).symm g'
    refine ⟨g, ?_, ?_⟩
    · simpa [g] using hg'
    · have hg'normal' :
          -dotProductEquiv ℝ (Fin n) g ∈ normal_cone (standardSimplex ℝ (Fin n)) xStar := by
        simpa [g] using hg'normal
      exact (neg_dotProductEquiv_mem_normal_cone_stdSimplex_iff_exists_multiplier hxStar).mp
        hg'normal'
  · rintro ⟨g, hg, μ, hμ⟩
    apply howner.mpr
    refine ⟨dotProductEquiv ℝ (Fin n) g, hg, ?_⟩
    exact (neg_dotProductEquiv_mem_normal_cone_stdSimplex_iff_exists_multiplier hxStar).mpr
      ⟨μ, hμ⟩

/-- The real standard simplex on `Fin n` is nonempty when `n > 0`. -/
theorem stdSimplex_nonempty_of_pos {n : ℕ} (hn : 0 < n) :
    (standardSimplex ℝ (Fin n)).Nonempty :=
  ⟨_, single_mem_standardSimplex ℝ (⟨0, hn⟩ : Fin n)⟩

end
