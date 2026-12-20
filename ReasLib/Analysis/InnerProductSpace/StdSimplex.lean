/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.PNat.Defs
public import ReasLib.Analysis.Seminorm.QuadraticDistance
public import ReasLib.Analysis.Convex.StandardSimplex

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The standard simplex in Euclidean coordinates

Transporting the coordinate simplex into a finite Euclidean space preserves
convexity and closedness. With a nonempty index type it is nonempty, and any two
of its points have squared distance at most two. Its barycenter has uniform
coordinates, and the quadratic prox function is half the squared distance to
that barycenter. In the plane, the convex hull of the origin and the two
coordinate unit vectors consists of the nonnegative vectors with coordinate
sum at most one.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapters 6 and 9.
* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*, Chapter 6.
* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*, Chapter 1.
-/

public section

namespace EuclideanSpace

variable (ι : Type*) [Fintype ι]

/-- The standard simplex transported through `WithLp.toLp 2` into Euclidean space
is nonempty when the coordinate index type is nonempty. -/
theorem stdSimplex_nonempty [Nonempty ι] :
    (WithLp.toLp 2 '' (standardSimplex ℝ ι) : Set (EuclideanSpace ℝ ι)).Nonempty := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨WithLp.toLp 2 (Pi.single i 1), ?_⟩
  exact ⟨Pi.single i 1, single_mem_standardSimplex ℝ i, rfl⟩

/-- The standard simplex transported through `WithLp.toLp 2` into Euclidean space is convex. -/
theorem stdSimplex_convex :
    Convex ℝ (WithLp.toLp 2 '' (standardSimplex ℝ ι) : Set (EuclideanSpace ℝ ι)) := by
  show Convex ℝ
    (((WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap) '' (standardSimplex ℝ ι))
  exact (convex_standardSimplex ℝ ι).linear_image
    ((WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap)

/-- The standard simplex transported through `WithLp.toLp 2` into Euclidean space is closed. -/
theorem stdSimplex_isClosed :
    IsClosed (WithLp.toLp 2 '' (standardSimplex ℝ ι) : Set (EuclideanSpace ℝ ι)) := by
  exact ((isCompact_standardSimplex ℝ ι).image
    (PiLp.continuous_toLp (p := (2 : ENNReal)) (β := fun _ : ι ↦ ℝ))).isClosed

end EuclideanSpace

/-- The canonical barycenter of the standard simplex with positive dimension `n`,
transported to Euclidean space by the inverse coordinate equivalence. -/
noncomputable abbrev EuclideanSpace.stdSimplexBarycenter (n : ℕ+) :
    EuclideanSpace ℝ (Fin (n : ℕ)) :=
  (EuclideanSpace.equiv (Fin (n : ℕ)) ℝ).symm
    (standardSimplex.barycenter : standardSimplex ℝ (Fin (n : ℕ)))

namespace EuclideanSpace

/-- The quadratic prox function on the standard simplex of positive dimension `n` is half
the squared Euclidean distance to its uniform barycenter. The inverse coordinate equivalence
views each simplex point in Euclidean space. -/
noncomputable abbrev stdSimplexQuadraticProx (n : ℕ+) :
    standardSimplex ℝ (Fin (n : ℕ)) → ℝ :=
  fun x ↦ quadraticDistanceTo (stdSimplexBarycenter n)
    ((EuclideanSpace.equiv (Fin (n : ℕ)) ℝ).symm x)

/-- Each coordinate of the standard simplex barycenter transported to Euclidean space is `1 / n`. -/
theorem stdSimplexBarycenter_apply (n : ℕ+) (i : Fin n) :
    (stdSimplexBarycenter n).ofLp i = (1 : ℝ) / n := by
  change (standardSimplex.barycenter : standardSimplex ℝ (Fin (n : ℕ))).val i = (1 : ℝ) / n
  simpa only [Fintype.card_fin, one_div] using
    (standardSimplex.barycenter_apply (𝕜 := ℝ) i)

/-- The quadratic prox function at a standard simplex point `x` is half the sum of the
squares of the coordinate differences `x i - 1 / n`. -/
theorem stdSimplexQuadraticProx_apply (n : ℕ+) (x : standardSimplex ℝ (Fin (n : ℕ))) :
    stdSimplexQuadraticProx n x =
      (1 / 2 : ℝ) * ∑ i : Fin n, (x i - (1 : ℝ) / n) ^ (2 : ℕ) := by
  rw [stdSimplexQuadraticProx, quadraticDistanceTo_apply, EuclideanSpace.real_norm_sq_eq]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _
  change (x i - (stdSimplexBarycenter n).ofLp i) ^ (2 : ℕ) =
    (x i - (1 : ℝ) / n) ^ (2 : ℕ)
  rw [stdSimplexBarycenter_apply]

/-- Two points of the transported standard simplex have squared Euclidean distance at most
`2`. -/
theorem norm_sq_sub_le_two_of_mem_stdSimplex {ι : Type*} [Fintype ι]
    {x y : EuclideanSpace ℝ ι}
    (hx : x ∈ WithLp.toLp 2 '' stdSimplex ℝ ι)
    (hy : y ∈ WithLp.toLp 2 '' stdSimplex ℝ ι) :
    ‖x - y‖ ^ (2 : ℕ) ≤ 2 := by
  rcases hx with ⟨x', hx', rfl⟩
  rcases hy with ⟨y', hy', rfl⟩
  -- Rewrite the Euclidean norm in coordinates and compare each coordinate square by `a² ≤ a`.
  calc
    ‖WithLp.toLp 2 x' - WithLp.toLp 2 y'‖ ^ (2 : ℕ) = ∑ i, (x' i - y' i) ^ (2 : ℕ) := by
      simpa using (EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 (x' - y')))
    _ ≤ ∑ i, (x' i + y' i) := by
      refine Finset.sum_le_sum ?_
      intro i hi
      have hx0 : 0 ≤ x' i := hx'.1 i
      have hy0 : 0 ≤ y' i := hy'.1 i
      have hx1 : x' i ≤ 1 := (mem_Icc_of_mem_stdSimplex hx' i).2
      have hy1 : y' i ≤ 1 := (mem_Icc_of_mem_stdSimplex hy' i).2
      nlinarith
    _ = 2 := by
      rw [Finset.sum_add_distrib, hx'.2, hy'.2]
      norm_num

end EuclideanSpace

/-- The uniform point of the Euclidean standard simplex of positive dimension `n`,
obtained by transporting the coordinate simplex barycenter. -/
@[expose] noncomputable abbrev uniform_simplex_point {n : ℕ} (hn : 0 < n) :
    (WithLp.toLp 2 '' stdSimplex ℝ (Fin n) : Set (EuclideanSpace ℝ (Fin n))) :=
  let b : stdSimplex ℝ (Fin n) :=
    @stdSimplex.barycenter (Fin n) _ ℝ _ _ _ (Fin.pos_iff_nonempty.mp hn)
  ⟨EuclideanSpace.stdSimplexBarycenter ⟨n, hn⟩, ⟨b.val, b.property, rfl⟩⟩

/-- The uniform simplex point has every ambient Euclidean coordinate equal to `1 / n`. -/
@[simp] theorem coe_uniform_simplex_point {n : ℕ} (hn : 0 < n) :
    (uniform_simplex_point hn : EuclideanSpace ℝ (Fin n)) =
      WithLp.toLp 2 (fun _ : Fin n ↦ 1 / (n : ℝ)) := by
  ext i
  exact EuclideanSpace.stdSimplexBarycenter_apply ⟨n, hn⟩ i

/-- A Euclidean vector lies in the transported standard simplex exactly when its coordinate
vector lies in the standard simplex. -/
lemma memDelta_iff_ofLp_mem_stdSimplex {n : ℕ} {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ WithLp.toLp 2 '' stdSimplex ℝ (Fin n) ↔ z.ofLp ∈ stdSimplex ℝ (Fin n) := by
  constructor
  · intro hz
    rcases hz with ⟨z', hz', rfl⟩
    simpa
  · intro hz
    refine ⟨z.ofLp, hz, ?_⟩
    exact WithLp.toLp_ofLp (p := (2 : ENNReal)) z

namespace EuclideanSpace

open scoped BigOperators

/-- The range of the coordinate unit vectors in the Euclidean plane is the two-point set
consisting of the first and second unit vertices. -/
private lemma range_unitBasis_fin_two :
    Set.range (fun i : Fin 2 ↦ EuclideanSpace.single i (1 : ℝ)) =
      ({EuclideanSpace.single 0 1, EuclideanSpace.single 1 1} :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  ext y
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- The origin differs from the first coordinate unit vertex in the Euclidean plane. -/
private lemma zero_ne_unitVertex_zero :
    (0 : EuclideanSpace ℝ (Fin 2)) ≠ EuclideanSpace.single 0 1 := by
  intro h
  have h0 : (0 : ℝ) = 1 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  exact zero_ne_one h0

/-- The origin differs from the second coordinate unit vertex in the Euclidean plane. -/
private lemma zero_ne_unitVertex_one :
    (0 : EuclideanSpace ℝ (Fin 2)) ≠ EuclideanSpace.single 1 1 := by
  intro h
  have h1 : (0 : ℝ) = 1 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  exact zero_ne_one h1

/-- The two coordinate unit vertices in the Euclidean plane are distinct. -/
private lemma unitVertex_zero_ne_one :
    (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) ≠ EuclideanSpace.single 1 1 := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp [h01] at h0

/-- Inserting the origin into the range of the coordinate unit vectors in the Euclidean plane
gives the three vertices of the unit triangle. -/
private lemma insert_zero_range_unitBasis_fin_two :
    Set.insert (0 : EuclideanSpace ℝ (Fin 2))
        (Set.range (fun i : Fin 2 ↦ EuclideanSpace.single i (1 : ℝ))) =
      ({0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1} :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [range_unitBasis_fin_two]
  rfl

/-- A point lies in the convex hull of the origin and the two coordinate unit vertices exactly
when both coordinates are nonnegative and their sum is at most one. -/
private lemma mem_unitTriangleHull_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ convexHull ℝ ({0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1} :
        Set (EuclideanSpace ℝ (Fin 2))) ↔
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 := by
  classical
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := Ne.symm h01
  change x ∈ convexHull ℝ ({0, e0, e1} : Set (EuclideanSpace ℝ (Fin 2))) ↔ _
  constructor
  · intro hx
    have hx' : x ∈ convexHull ℝ
        (({0, e0, e1} : Finset (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) := by
      simpa only [Finset.coe_insert, Finset.coe_singleton] using hx
    rcases Finset.mem_convexHull'.mp hx' with ⟨w, hw_nonneg, hw_sum, hw_eq⟩
    have hw0 : 0 ≤ w 0 := hw_nonneg 0 (by simp)
    have hwe0 : 0 ≤ w e0 := hw_nonneg e0 (by simp)
    have hwe1 : 0 ≤ w e1 := hw_nonneg e1 (by simp)
    have hz : 0 ∉ ({e0, e1} : Finset (EuclideanSpace ℝ (Fin 2))) := by
      simp [show 0 ≠ e0 from zero_ne_unitVertex_zero, show 0 ≠ e1 from zero_ne_unitVertex_one]
    have he : e0 ∉ ({e1} : Finset (EuclideanSpace ℝ (Fin 2))) := by
      exact Finset.notMem_singleton.mpr unitVertex_zero_ne_one
    rw [Finset.sum_insert hz, Finset.sum_insert he, Finset.sum_singleton] at hw_sum hw_eq
    -- Evaluating the barycentric combination recovers the two unit-vertex weights.
    have hx0 : w e0 = x 0 := by
      simpa [e0, e1, h01] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hw_eq
    have hx1 : w e1 = x 1 := by
      simpa [e0, e1, h10] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hw_eq
    refine ⟨hx0 ▸ hwe0, hx1 ▸ hwe1, ?_⟩
    linarith
  · rintro ⟨hx0, hx1, hsum⟩
    -- The unused part of the total weight is assigned to the origin.
    let w : Fin 3 → ℝ := Fin.cases (1 - x 0 - x 1) (Fin.cases (x 0) (fun _ ↦ x 1))
    let z : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      Fin.cases 0 (Fin.cases e0 (fun _ ↦ e1))
    have hw_nonneg : ∀ i, 0 ≤ w i := by
      intro i
      fin_cases i
      · change 0 ≤ 1 - x 0 - x 1
        linarith
      · exact hx0
      · exact hx1
    have hw_sum : ∑ i, w i = 1 := by
      rw [Fin.sum_univ_three]
      change (1 - x 0 - x 1) + x 0 + x 1 = 1
      linarith
    have hz_mem : ∀ i, z i ∈ ({0, e0, e1} : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro i
      fin_cases i
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)
    have hw_eq : ∑ i, w i • z i = x := by
      rw [Fin.sum_univ_three]
      change (1 - x 0 - x 1) • (0 : EuclideanSpace ℝ (Fin 2)) +
        x 0 • e0 + x 1 • e1 = x
      apply PiLp.ext
      intro i
      fin_cases i
      · change (_ : EuclideanSpace ℝ (Fin 2)) 0 = x 0
        simp [e0, e1, h01]
      · change (_ : EuclideanSpace ℝ (Fin 2)) 1 = x 1
        simp [e0, e1, h10]
    exact mem_convexHull_of_exists_fintype w z hw_nonneg hw_sum hz_mem hw_eq

/-- The convex hull of the origin and the two coordinate unit vectors in the Euclidean plane
is the closed triangle of points with nonnegative coordinates whose sum is at most one. -/
theorem convexHull_zero_unitBasis_fin_two :
    convexHull ℝ
        (Set.insert (0 : EuclideanSpace ℝ (Fin 2))
          (Set.range (fun i : Fin 2 ↦ EuclideanSpace.single i (1 : ℝ)))) =
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1} := by
  rw [insert_zero_range_unitBasis_fin_two]
  exact Set.ext mem_unitTriangleHull_iff

end EuclideanSpace
