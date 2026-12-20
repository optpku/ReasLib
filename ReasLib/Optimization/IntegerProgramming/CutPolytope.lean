/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Combinatorics.SimpleGraph.CutCoordinates
public import ReasLib.Analysis.Convex.PolytopeSkeleton
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import ReasLib.Analysis.Convex.SupportingHyperplane
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The cut polytope of a complete graph

The convex hull of the cut-incidence vectors has full affine span in the unordered
edge coordinates, and each cut-incidence vector is an extreme point. A supporting
functional for any two distinct cut vectors exposes the segment joining them, so the
polytope skeleton has an edge between every pair of distinct cut vertices.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Chapter 3.
-/

open scoped BigOperators

@[expose] public section

noncomputable section

namespace CompleteGraphCut

/-- The set of cut-incidence vectors of the complete graph on `Fin n`. -/
def vertices (n : ℕ) : Set (complete_graph_edges n → ℝ) :=
  Set.range fun W : Finset (Fin n) ↦ completeGraphCutIncidenceVector W

/-- The cut polytope of the complete graph on `Fin n` is the convex hull of its cut-incidence
vectors. -/
def polytope (n : ℕ) : Set (complete_graph_edges n → ℝ) :=
  convexHull ℝ (vertices n)

/-- The cut-incidence vector of every vertex subset belongs to the cut polytope. -/
lemma incidenceVector_mem_polytope {n : ℕ} (W : Finset (Fin n)) :
    completeGraphCutIncidenceVector W ∈ polytope n := by
  rw [polytope]
  exact subset_convexHull ℝ (vertices n) ⟨W, rfl⟩

private lemma incidenceVector_empty {n : ℕ} :
    completeGraphCutIncidenceVector (∅ : Finset (Fin n)) = 0 := by
  ext e
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | h u v =>
      rw [completeGraphCutIncidenceVector_apply_pair (∅ : Finset (Fin n)) u v he]
      simp

private theorem basisFun_eq_half_singletons_sub_pair {n : ℕ} {u v : Fin n}
    (h : ¬ (s(u, v) : Sym2 (Fin n)).IsDiag) :
    Pi.basisFun ℝ (complete_graph_edges n) ⟨s(u, v), h⟩ =
      (1 / 2 : ℝ) •
        (completeGraphCutIncidenceVector ({u} : Finset (Fin n)) + completeGraphCutIncidenceVector ({v} : Finset (Fin n)) -
          completeGraphCutIncidenceVector ({u, v} : Finset (Fin n))) := by
  have huv : u ≠ v := by
    simpa [Sym2.mk_isDiag_iff] using h
  ext e
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | h x y =>
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply]
      rw [completeGraphCutIncidenceVector_apply_pair ({u} : Finset (Fin n)) x y he]
      rw [completeGraphCutIncidenceVector_apply_pair ({v} : Finset (Fin n)) x y he]
      rw [completeGraphCutIncidenceVector_apply_pair ({u, v} : Finset (Fin n)) x y he]
      have hxy : x ≠ y := by
        simpa [Sym2.mk_isDiag_iff] using he
      by_cases hx : x ∈ ({u, v} : Finset (Fin n))
      · by_cases hy : y ∈ ({u, v} : Finset (Fin n))
        · have hx' : x = u ∨ x = v := by
            simpa using hx
          have hy' : y = u ∨ y = v := by
            simpa using hy
          have hsxy : (⟨s(x, y), he⟩ : complete_graph_edges n) = ⟨s(u, v), h⟩ := by
            apply Subtype.ext
            rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
            · cases hxy rfl
            · rfl
            · simp
            · cases hxy rfl
          rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
          · cases hxy rfl
          · norm_num [Pi.basisFun_apply, hsxy, hxy, eq_comm]
          · norm_num [Pi.basisFun_apply, hsxy, hxy, eq_comm]
          · cases hxy rfl
        · have hy' : y ≠ u ∧ y ≠ v := by
            simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using hy
          have hsxy : (⟨s(x, y), he⟩ : complete_graph_edges n) ≠ ⟨s(u, v), h⟩ := by
            intro hxy'
            have hsxy' : s(x, y) = s(u, v) := congrArg Subtype.val hxy'
            rw [Sym2.eq_iff] at hsxy'
            rcases hsxy' with hxy'' | hxy''
            · exact hy (by simp [hxy''.2])
            · exact hy (by simp [hxy''.2])
          have hx' : x = u ∨ x = v := by
            simpa using hx
          rcases hx' with rfl | rfl
          · simp [Pi.basisFun_apply, hsxy, hy'.1, hy'.2, huv]
          · simp [Pi.basisFun_apply, hsxy, hy'.1, hy'.2, huv, eq_comm]
      · by_cases hy : y ∈ ({u, v} : Finset (Fin n))
        · have hx' : x ≠ u ∧ x ≠ v := by
            simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using hx
          have hsxy : (⟨s(x, y), he⟩ : complete_graph_edges n) ≠ ⟨s(u, v), h⟩ := by
            intro hxy'
            have hsxy' : s(x, y) = s(u, v) := congrArg Subtype.val hxy'
            rw [Sym2.eq_iff] at hsxy'
            rcases hsxy' with hxy'' | hxy''
            · exact hx (by simp [hxy''.1])
            · exact hx (by simp [hxy''.1])
          have hy' : y = u ∨ y = v := by
            simpa using hy
          rcases hy' with rfl | rfl
          · simp [Pi.basisFun_apply, hsxy, hx'.1, hx'.2, huv]
          · simp [Pi.basisFun_apply, hsxy, hx'.1, hx'.2, huv, eq_comm]
        · have hx' : x ≠ u ∧ x ≠ v := by
            simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using hx
          have hy' : y ≠ u ∧ y ≠ v := by
            simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using hy
          have hsxy : (⟨s(x, y), he⟩ : complete_graph_edges n) ≠ ⟨s(u, v), h⟩ := by
            intro hxy'
            have hsxy' : s(x, y) = s(u, v) := congrArg Subtype.val hxy'
            rw [Sym2.eq_iff] at hsxy'
            rcases hsxy' with hxy'' | hxy''
            · exact hx (by simp [hxy''.1])
            · exact hx (by simp [hxy''.1])
          simp [Pi.basisFun_apply, hsxy, hx'.1, hx'.2, hy'.1, hy'.2]

private theorem basisFun_mem_span_polytope {n : ℕ} (e : complete_graph_edges n) :
    Pi.basisFun ℝ (complete_graph_edges n) e ∈ Submodule.span ℝ (polytope n) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | h u v =>
      rw [basisFun_eq_half_singletons_sub_pair he]
      refine Submodule.smul_mem _ _ ?_
      have hu :
          completeGraphCutIncidenceVector ({u} : Finset (Fin n)) ∈
            Submodule.span ℝ (polytope n) :=
        Submodule.subset_span (incidenceVector_mem_polytope ({u} : Finset (Fin n)))
      have hv :
          completeGraphCutIncidenceVector ({v} : Finset (Fin n)) ∈
            Submodule.span ℝ (polytope n) :=
        Submodule.subset_span (incidenceVector_mem_polytope ({v} : Finset (Fin n)))
      have huv :
          completeGraphCutIncidenceVector ({u, v} : Finset (Fin n)) ∈
            Submodule.span ℝ (polytope n) :=
        Submodule.subset_span (incidenceVector_mem_polytope ({u, v} : Finset (Fin n)))
      exact Submodule.sub_mem _ (Submodule.add_mem _ hu hv) huv

/-- The cut polytope of the complete graph on `Fin n` is full-dimensional in the space of
real-valued functions on its edges. -/
theorem affineSpan_eq_top (n : ℕ) :
    affineSpan ℝ (polytope n) = ⊤ := by
  let P : Set (complete_graph_edges n → ℝ) := polytope n
  have hzero_mem : (0 : complete_graph_edges n → ℝ) ∈ P := by
    simpa [P, incidenceVector_empty] using
      incidenceVector_mem_polytope (∅ : Finset (Fin n))
  have h_aff :
      affineSpan ℝ P = (Submodule.span ℝ P).toAffineSubspace := by
    ext x
    rw [← Set.insert_eq_of_mem hzero_mem, Submodule.mem_toAffineSubspace]
    change x ∈ (affineSpan ℝ (insert 0 P) : Set (complete_graph_edges n → ℝ)) ↔
      x ∈ Submodule.span ℝ (insert 0 P)
    rw [affineSpan_insert_zero, Submodule.span_insert_zero]
    rfl
  have hspan : Submodule.span ℝ P = ⊤ := by
    refine top_unique ?_
    intro x _
    have hbasis :
        ∀ e : complete_graph_edges n,
          Pi.basisFun ℝ (complete_graph_edges n) e ∈ Submodule.span ℝ P := by
      intro e
      simpa [P] using basisFun_mem_span_polytope e
    have hxrepr : x = ∑ e, x e • Pi.basisFun ℝ (complete_graph_edges n) e := by
      simpa using ((Pi.basisFun ℝ (complete_graph_edges n)).sum_repr x).symm
    rw [hxrepr]
    refine Submodule.sum_mem _ fun e _ ↦ ?_
    exact Submodule.smul_mem _ _ (hbasis e)
  calc
    affineSpan ℝ P = (Submodule.span ℝ P).toAffineSubspace := h_aff
    _ = (⊤ : Submodule ℝ (complete_graph_edges n → ℝ)).toAffineSubspace := by rw [hspan]
    _ = ⊤ := by
      ext x
      simp [Submodule.mem_toAffineSubspace]

/-- Every cut-incidence vector has only `0` and `1` edge coordinates. -/
lemma vertices_subset_zeroOne {n : ℕ} :
    vertices n ⊆ {x : complete_graph_edges n → ℝ | ∀ e, x e = 0 ∨ x e = 1} := by
  intro x hx
  rcases hx with ⟨W, rfl⟩
  intro e
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | h u v =>
      -- On each concrete edge, the cut-incidence value is visibly either `0` or `1`.
      change completeGraphCutIncidenceVector W ⟨s(u, v), he⟩ = 0 ∨ completeGraphCutIncidenceVector W ⟨s(u, v), he⟩ = 1
      rw [completeGraphCutIncidenceVector_apply_pair W u v he]
      by_cases huv : (u ∈ W) = (v ∈ W)
      · left
        simp [huv]
      · right
        simp [huv]

/-- The cut vertices lie in the ambient unit box on edge coordinates. -/
private lemma vertices_subset_unitBox (n : ℕ) :
    vertices n ⊆ Set.univ.pi (fun _ : complete_graph_edges n ↦ Set.Icc (0 : ℝ) 1) := by
  intro x hx
  rw [Set.mem_univ_pi]
  intro e
  rcases vertices_subset_zeroOne hx e with h0 | h1
  · rw [h0]
    simp
  · rw [h1]
    simp

/-- The extreme points of the ambient unit box are exactly the `0/1`
edge vectors. -/
private lemma extremePoints_unitBox (n : ℕ) :
    (Set.univ.pi (fun _ : complete_graph_edges n ↦ Set.Icc (0 : ℝ) 1)).extremePoints ℝ =
      {x : complete_graph_edges n → ℝ | ∀ e, x e = 0 ∨ x e = 1} := by
  -- Compute the extreme points coordinatewise and simplify the interval case.
  rw [extremePoints_pi]
  ext x
  simp [zero_le_one]

/-- The cut polytope is contained in the ambient unit box. -/
lemma polytope_subset_unitBox (n : ℕ) :
    polytope n ⊆ Set.univ.pi (fun _ : complete_graph_edges n ↦ Set.Icc (0 : ℝ) 1) := by
  -- The convex hull stays inside any convex set containing all cut vertices.
  rw [polytope]
  refine convexHull_min (vertices_subset_unitBox n) ?_
  exact convex_pi fun _ _ ↦ convex_Icc (0 : ℝ) 1

/-- Every cut-incidence vector is an extreme point of the cut polytope. -/
theorem incidenceVector_mem_extremePoints {n : ℕ} (W : Finset (Fin n)) :
    completeGraphCutIncidenceVector W ∈ (polytope n).extremePoints ℝ := by
  have hxHull : completeGraphCutIncidenceVector W ∈ polytope n := by
    -- Every generator belongs to the convex hull that defines the cut polytope.
    rw [polytope]
    exact subset_convexHull ℝ (vertices n) ⟨W, rfl⟩
  have hxBox :
      completeGraphCutIncidenceVector W ∈
        (Set.univ.pi (fun _ : complete_graph_edges n ↦ Set.Icc (0 : ℝ) 1)).extremePoints ℝ := by
    -- The `0/1` description identifies `x` as an extreme point of the ambient unit box.
    rw [extremePoints_unitBox]
    exact vertices_subset_zeroOne ⟨W, rfl⟩
  -- Transfer extremality from the ambient unit box to the smaller convex hull.
  exact
    inter_extremePoints_subset_extremePoints_of_subset (polytope_subset_unitBox n)
      ⟨hxHull, hxBox⟩

/-- Every cut-incidence vector of the cut polytope is an extreme point. -/
theorem vertices_subset_extremePoints (n : ℕ) :
    vertices n ⊆ (polytope n).extremePoints ℝ := by
  rintro _ ⟨W, rfl⟩
  exact incidenceVector_mem_extremePoints W

namespace Separator

/-- The four-region separator for two cut vectors has coordinate coefficients `x^S + x^T - 1`. -/
def coeff {n : ℕ} (S T : Finset (Fin n)) : complete_graph_edges n → ℝ :=
  fun e ↦ completeGraphCutIncidenceVector S e + completeGraphCutIncidenceVector T e - 1

/-- The separator coefficients define a continuous linear functional by
summing the coordinate projections against those coefficients. -/
noncomputable def functional {n : ℕ} (S T : Finset (Fin n)) :
    StrongDual ℝ (complete_graph_edges n → ℝ) :=
  ∑ e, coeff S T e • ContinuousLinearMap.proj e

/-- The separator functional evaluates as the sum of the coefficients times the corresponding coordinates. -/
lemma functional_apply {n : ℕ} (S T : Finset (Fin n))
    (x : complete_graph_edges n → ℝ) :
    functional S T x = ∑ e, coeff S T e * x e := by
  -- Expand the finite sum of coordinate projections and simplify the scalar action.
  simp [functional, coeff, mul_comm]

/-- Each separator coefficient is one of `-1`, `0`, or `1`. -/
lemma coeff_eq_neg_one_or_zero_or_one {n : ℕ} (S T : Finset (Fin n))
    (e : complete_graph_edges n) :
    coeff S T e = -1 ∨
      coeff S T e = 0 ∨ coeff S T e = 1 := by
  have hS01 : completeGraphCutIncidenceVector S e = 0 ∨ completeGraphCutIncidenceVector S e = 1 := by
    simpa using vertices_subset_zeroOne (n := n) ⟨S, rfl⟩ e
  have hT01 : completeGraphCutIncidenceVector T e = 0 ∨ completeGraphCutIncidenceVector T e = 1 := by
    simpa using vertices_subset_zeroOne (n := n) ⟨T, rfl⟩ e
  rcases hS01 with hS | hS <;> rcases hT01 with hT | hT <;>
    simp [coeff, hS, hT]

/-- On every coordinate in the unit box, the separator contribution is at
most the common endpoint contribution `x^S_e x^T_e`. -/
private lemma edge_bound {n : ℕ} (S T : Finset (Fin n)) (e : complete_graph_edges n)
    {x : complete_graph_edges n → ℝ} (hx0 : 0 ≤ x e) (hx1 : x e ≤ 1) :
    coeff S T e * x e ≤ completeGraphCutIncidenceVector S e * completeGraphCutIncidenceVector T e := by
  have hS01 : completeGraphCutIncidenceVector S e = 0 ∨ completeGraphCutIncidenceVector S e = 1 := by
    simpa using vertices_subset_zeroOne (n := n) ⟨S, rfl⟩ e
  have hT01 : completeGraphCutIncidenceVector T e = 0 ∨ completeGraphCutIncidenceVector T e = 1 := by
    simpa using vertices_subset_zeroOne (n := n) ⟨T, rfl⟩ e
  rcases hS01 with hS | hS
  · rcases hT01 with hT | hT
    · -- When both endpoint cuts vanish on `e`, the separator coefficient is `-1`.
      have hxneg : -x e ≤ 0 := by linarith
      simpa [coeff, hS, hT] using hxneg
    · -- When exactly one endpoint cut uses `e`, the separator coefficient is `0`.
      simp [coeff, hS, hT]
  · rcases hT01 with hT | hT
    · -- This is the symmetric mixed case.
      simp [coeff, hS, hT]
    · -- When both endpoint cuts use `e`, the separator coefficient is `1`.
      simpa [coeff, hS, hT] using hx1

/-- On each coordinate, the separator coefficient times the left cut coordinate equals the product of the two cut coordinates. -/
private lemma coeff_mul_left {n : ℕ} (S T : Finset (Fin n))
    (e : complete_graph_edges n) :
    coeff S T e * completeGraphCutIncidenceVector S e =
      completeGraphCutIncidenceVector S e * completeGraphCutIncidenceVector T e := by
  have hS01 : completeGraphCutIncidenceVector S e = 0 ∨ completeGraphCutIncidenceVector S e = 1 := by
    simpa using vertices_subset_zeroOne (n := n) ⟨S, rfl⟩ e
  have hT01 : completeGraphCutIncidenceVector T e = 0 ∨ completeGraphCutIncidenceVector T e = 1 := by
    simpa using vertices_subset_zeroOne (n := n) ⟨T, rfl⟩ e
  rcases hS01 with hS | hS
  · rcases hT01 with hT | hT <;> simp [coeff, hS, hT]
  · rcases hT01 with hT | hT <;> simp [coeff, hS, hT]

/-- On each coordinate, the separator coefficient times the right cut coordinate equals the product of the two cut coordinates. -/
private lemma coeff_mul_right {n : ℕ} (S T : Finset (Fin n))
    (e : complete_graph_edges n) :
    coeff S T e * completeGraphCutIncidenceVector T e =
      completeGraphCutIncidenceVector S e * completeGraphCutIncidenceVector T e := by
  have hS01 : completeGraphCutIncidenceVector S e = 0 ∨ completeGraphCutIncidenceVector S e = 1 := by
    simpa using vertices_subset_zeroOne (n := n) ⟨S, rfl⟩ e
  have hT01 : completeGraphCutIncidenceVector T e = 0 ∨ completeGraphCutIncidenceVector T e = 1 := by
    simpa using vertices_subset_zeroOne (n := n) ⟨T, rfl⟩ e
  rcases hS01 with hS | hS
  · rcases hT01 with hT | hT <;> simp [coeff, hS, hT]
  · rcases hT01 with hT | hT <;> simp [coeff, hS, hT]

/-- The separator is valid on the whole cut polytope and tight at both
endpoint cut vectors. -/
lemma valid_and_endpoint_tight {n : ℕ} (S T : Finset (Fin n)) :
    let l := functional S T
    let β := ∑ e, completeGraphCutIncidenceVector S e * completeGraphCutIncidenceVector T e
    l (completeGraphCutIncidenceVector S) = β ∧
      l (completeGraphCutIncidenceVector T) = β ∧
      ∀ x ∈ polytope n, l x ≤ β := by
  classical
  intro l β
  refine ⟨?_, ?_, ?_⟩
  · -- Summing the coordinatewise endpoint identity yields the claimed value at `x^S`.
    rw [functional_apply]
    simp_rw [coeff_mul_left]
    simp [β]
  · -- The same coordinatewise identity gives the value at `x^T`.
    rw [functional_apply]
    simp_rw [coeff_mul_right]
    simp [β]
  · intro x hxP
    -- The unit-box containment gives the coordinatewise bounds used by the separator argument.
    have hxBox := polytope_subset_unitBox (n := n) hxP
    rw [Set.mem_univ_pi] at hxBox
    rw [functional_apply]
    calc
      ∑ e, coeff S T e * x e ≤
          ∑ e, completeGraphCutIncidenceVector S e * completeGraphCutIncidenceVector T e := by
        refine Finset.sum_le_sum ?_
        intro e he
        exact edge_bound S T e (hxBox e).1 (hxBox e).2
      _ = β := rfl

/-- On a `0/1` agreement coordinate, separator tightness forces the third
coordinate to equal the common endpoint value. -/
private lemma zeroOne_tight_eq_of_agree {a c : ℝ}
    (ha01 : a = 0 ∨ a = 1)
    (htight : (a + a - 1) * c = a * a) :
    c = a := by
  -- The two possible endpoint values reduce the equality to either `-c = 0` or `c = 1`.
  rcases ha01 with rfl | rfl <;> linarith

/-- A `0/1` value matching the xor with a fixed pivot equals the target
`0/1` value. -/
private lemma zeroOne_eq_of_xor_eq {p q s t : ℝ}
    (hs01 : s = 0 ∨ s = 1)
    (hq01 : q = 0 ∨ q = 1)
    (ht01 : t = 0 ∨ t = 1)
    (hps : p = s)
    (hxor : (if p = q then (0 : ℝ) else 1) = if s = t then 0 else 1) :
    q = t := by
  -- Once the pivot values agree, there are only finitely many `0/1` xor patterns to inspect.
  subst hps
  rcases hs01 with rfl | rfl <;>
    rcases hq01 with rfl | rfl <;>
    rcases ht01 with rfl | rfl <;>
    simp at hxor ⊢

/-- For `0/1` pairs, replacing both entries by their complements does not
change the xor value. -/
private lemma zeroOne_xor_eq_of_ne {a b c d : ℝ}
    (ha01 : a = 0 ∨ a = 1)
    (hb01 : b = 0 ∨ b = 1)
    (hc01 : c = 0 ∨ c = 1)
    (hd01 : d = 0 ∨ d = 1)
    (hab : a ≠ b)
    (hcd : c ≠ d) :
    (if a = c then (0 : ℝ) else 1) = if b = d then 0 else 1 := by
  -- Distinct `0/1` values are complements, so equality/non-equality is preserved in both pairs.
  rcases ha01 with rfl | rfl <;>
    rcases hb01 with rfl | rfl <;>
    rcases hc01 with rfl | rfl <;>
    rcases hd01 with rfl | rfl <;>
    simp at hab hcd ⊢

/-- Among three `0/1` values, if the first two are different then the
third agrees with one of them. -/
private lemma zeroOne_eq_left_or_right {a b c : ℝ}
    (ha01 : a = 0 ∨ a = 1)
    (hb01 : b = 0 ∨ b = 1)
    (hc01 : c = 0 ∨ c = 1)
    (hab : a ≠ b) :
    c = a ∨ c = b := by
  -- Distinct `0/1` endpoints exhaust the only two possible values.
  rcases ha01 with rfl | rfl <;>
    rcases hb01 with rfl | rfl <;>
    rcases hc01 with rfl | rfl <;>
    simp at hab ⊢

/-- If the separator is tight at the cut vector `x^W`, then the
coordinatewise separator inequality is tight on every edge. -/
private lemma tight_edgewise {n : ℕ}
    (S T W : Finset (Fin n))
    (htight :
      functional S T (completeGraphCutIncidenceVector W) =
        ∑ e, completeGraphCutIncidenceVector S e * completeGraphCutIncidenceVector T e) :
    ∀ e : complete_graph_edges n,
      coeff S T e * completeGraphCutIncidenceVector W e =
        completeGraphCutIncidenceVector S e * completeGraphCutIncidenceVector T e := by
  intro e
  -- The sum of the nonnegative coordinate gaps is zero, so the chosen gap is zero as well.
  have hgap_sum :
      ∑ f, (completeGraphCutIncidenceVector S f * completeGraphCutIncidenceVector T f -
          coeff S T f * completeGraphCutIncidenceVector W f) = 0 := by
    calc
      ∑ f, (completeGraphCutIncidenceVector S f * completeGraphCutIncidenceVector T f -
          coeff S T f * completeGraphCutIncidenceVector W f)
          = (∑ f, completeGraphCutIncidenceVector S f * completeGraphCutIncidenceVector T f) -
              ∑ f, coeff S T f * completeGraphCutIncidenceVector W f := by
                rw [Finset.sum_sub_distrib]
      _ = (∑ f, completeGraphCutIncidenceVector S f * completeGraphCutIncidenceVector T f) -
            functional S T (completeGraphCutIncidenceVector W) := by
              rw [functional_apply]
      _ = 0 := by rw [htight, sub_self]
  have hgap_zero :
      ∀ f : complete_graph_edges n,
        completeGraphCutIncidenceVector S f * completeGraphCutIncidenceVector T f -
          coeff S T f * completeGraphCutIncidenceVector W f = 0 := by
    have hgap_zero_fun :
        (fun f : complete_graph_edges n ↦
          completeGraphCutIncidenceVector S f * completeGraphCutIncidenceVector T f -
            coeff S T f * completeGraphCutIncidenceVector W f) = 0 := by
      refine
      (Fintype.sum_eq_zero_iff_of_nonneg ?_).1 hgap_sum
      intro f
      have hW01 : completeGraphCutIncidenceVector W f = 0 ∨ completeGraphCutIncidenceVector W f = 1 := by
        simpa using vertices_subset_zeroOne (n := n) ⟨W, rfl⟩ f
      have hW0 : 0 ≤ completeGraphCutIncidenceVector W f := by
        rcases hW01 with hW | hW <;> linarith
      have hW1 : completeGraphCutIncidenceVector W f ≤ 1 := by
        rcases hW01 with hW | hW <;> linarith
      exact sub_nonneg.mpr (edge_bound S T f hW0 hW1)
    intro f
    simpa using congrArg (fun g : complete_graph_edges n → ℝ ↦ g f) hgap_zero_fun
  linarith [hgap_zero e]

/-- A cut vector tight on every separator coordinate agrees with one of the two distinct endpoint cut vectors on all root edges. -/
private lemma tightRootPattern_eq_left_or_right {n : ℕ}
    (S T W : Finset (Fin (n + 1)))
    (hxy : completeGraphCutIncidenceVector S ≠ completeGraphCutIncidenceVector T)
    (hedge :
      ∀ e : complete_graph_edges (n + 1),
        coeff S T e * completeGraphCutIncidenceVector W e =
          completeGraphCutIncidenceVector S e * completeGraphCutIncidenceVector T e) :
    (∀ u : Fin n, completeGraphCutIncidenceVector W (rootEdge u) = completeGraphCutIncidenceVector S (rootEdge u)) ∨
      (∀ u : Fin n, completeGraphCutIncidenceVector W (rootEdge u) = completeGraphCutIncidenceVector T (rootEdge u)) := by
  -- A root edge where the endpoints differ determines which endpoint is matched.
  have hS01 :
      ∀ u : Fin n,
        completeGraphCutIncidenceVector S (rootEdge u) = 0 ∨
          completeGraphCutIncidenceVector S (rootEdge u) = 1 := by
    intro u
    simpa using vertices_subset_zeroOne (n := n + 1) ⟨S, rfl⟩ (rootEdge u)
  have hT01 :
      ∀ u : Fin n,
        completeGraphCutIncidenceVector T (rootEdge u) = 0 ∨
          completeGraphCutIncidenceVector T (rootEdge u) = 1 := by
    intro u
    simpa using vertices_subset_zeroOne (n := n + 1) ⟨T, rfl⟩ (rootEdge u)
  have hW01 :
      ∀ u : Fin n,
        completeGraphCutIncidenceVector W (rootEdge u) = 0 ∨
          completeGraphCutIncidenceVector W (rootEdge u) = 1 := by
    intro u
    simpa using vertices_subset_zeroOne (n := n + 1) ⟨W, rfl⟩ (rootEdge u)
  have hpivot :
      ∃ u0 : Fin n,
        completeGraphCutIncidenceVector S (rootEdge u0) ≠ completeGraphCutIncidenceVector T (rootEdge u0) := by
    by_contra hpivot
    have hroot :
        ∀ u : Fin n,
          completeGraphCutIncidenceVector S (rootEdge u) = completeGraphCutIncidenceVector T (rootEdge u) := by
      intro u
      by_contra hu
      exact hpivot ⟨u, hu⟩
    exact hxy (incidenceVector_eq_of_root_values_eq S T hroot)
  rcases hpivot with ⟨u0, hu0diff⟩
  have hu0_choice :
      completeGraphCutIncidenceVector W (rootEdge u0) = completeGraphCutIncidenceVector S (rootEdge u0) ∨
        completeGraphCutIncidenceVector W (rootEdge u0) = completeGraphCutIncidenceVector T (rootEdge u0) := by
    exact zeroOne_eq_left_or_right (hS01 u0) (hT01 u0) (hW01 u0) hu0diff
  rcases hu0_choice with hu0W | hu0W
  · left
    intro u
    by_cases hu : completeGraphCutIncidenceVector S (rootEdge u) = completeGraphCutIncidenceVector T (rootEdge u)
    · -- Agreement root edges are forced directly by the separator equation.
      have htight_root :
          (completeGraphCutIncidenceVector S (rootEdge u) +
              completeGraphCutIncidenceVector S (rootEdge u) - 1) *
            completeGraphCutIncidenceVector W (rootEdge u) =
          completeGraphCutIncidenceVector S (rootEdge u) * completeGraphCutIncidenceVector S (rootEdge u) := by
        simpa [coeff, hu] using hedge (rootEdge u)
      exact zeroOne_tight_eq_of_agree (hS01 u) htight_root
    · by_cases huu0 : u = u0
      · simpa [huu0] using hu0W
      · -- On differing root edges, compare against the pivot via the pair edge `{u0.succ,u.succ}`.
        have hu0u : u0 ≠ u := fun h => huu0 h.symm
        have hpairST :
            completeGraphCutIncidenceVector S (succPairEdge u0 u hu0u) =
              completeGraphCutIncidenceVector T (succPairEdge u0 u hu0u) := by
          rw [incidenceVector_apply_succPair_eq_of_root_values S hu0u]
          rw [incidenceVector_apply_succPair_eq_of_root_values T hu0u]
          exact zeroOne_xor_eq_of_ne (hS01 u0) (hT01 u0) (hS01 u) (hT01 u) hu0diff hu
        have hpairS01 :
            completeGraphCutIncidenceVector S (succPairEdge u0 u hu0u) = 0 ∨
              completeGraphCutIncidenceVector S (succPairEdge u0 u hu0u) = 1 := by
          simpa using vertices_subset_zeroOne (n := n + 1) ⟨S, rfl⟩
            (succPairEdge u0 u hu0u)
        have hpairWS :
            completeGraphCutIncidenceVector W (succPairEdge u0 u hu0u) =
              completeGraphCutIncidenceVector S (succPairEdge u0 u hu0u) := by
          have htight_pair :
              (completeGraphCutIncidenceVector S (succPairEdge u0 u hu0u) +
                  completeGraphCutIncidenceVector S (succPairEdge u0 u hu0u) - 1) *
                completeGraphCutIncidenceVector W (succPairEdge u0 u hu0u) =
              completeGraphCutIncidenceVector S (succPairEdge u0 u hu0u) *
                completeGraphCutIncidenceVector S (succPairEdge u0 u hu0u) := by
            simpa [coeff, hpairST] using hedge (succPairEdge u0 u hu0u)
          exact zeroOne_tight_eq_of_agree hpairS01 htight_pair
        rw [incidenceVector_apply_succPair_eq_of_root_values W hu0u] at hpairWS
        rw [incidenceVector_apply_succPair_eq_of_root_values S hu0u] at hpairWS
        exact zeroOne_eq_of_xor_eq (hS01 u0) (hW01 u) (hS01 u) hu0W hpairWS
  · right
    intro u
    by_cases hu : completeGraphCutIncidenceVector S (rootEdge u) = completeGraphCutIncidenceVector T (rootEdge u)
    · -- Agreement root edges are forced directly by the separator equation.
      have htight_root :
          (completeGraphCutIncidenceVector T (rootEdge u) +
              completeGraphCutIncidenceVector T (rootEdge u) - 1) *
            completeGraphCutIncidenceVector W (rootEdge u) =
          completeGraphCutIncidenceVector T (rootEdge u) * completeGraphCutIncidenceVector T (rootEdge u) := by
        simpa [coeff, hu] using hedge (rootEdge u)
      exact zeroOne_tight_eq_of_agree (hT01 u) htight_root
    · by_cases huu0 : u = u0
      · simpa [huu0] using hu0W
      · -- The same pivot propagation works symmetrically from the right endpoint.
        have hu0u : u0 ≠ u := fun h => huu0 h.symm
        have hpairTS :
            completeGraphCutIncidenceVector T (succPairEdge u0 u hu0u) =
              completeGraphCutIncidenceVector S (succPairEdge u0 u hu0u) := by
          symm
          rw [incidenceVector_apply_succPair_eq_of_root_values S hu0u]
          rw [incidenceVector_apply_succPair_eq_of_root_values T hu0u]
          exact zeroOne_xor_eq_of_ne (hS01 u0) (hT01 u0) (hS01 u) (hT01 u) hu0diff hu
        have hpairT01 :
            completeGraphCutIncidenceVector T (succPairEdge u0 u hu0u) = 0 ∨
              completeGraphCutIncidenceVector T (succPairEdge u0 u hu0u) = 1 := by
          simpa using vertices_subset_zeroOne (n := n + 1) ⟨T, rfl⟩
            (succPairEdge u0 u hu0u)
        have hpairWT :
            completeGraphCutIncidenceVector W (succPairEdge u0 u hu0u) =
              completeGraphCutIncidenceVector T (succPairEdge u0 u hu0u) := by
          have htight_pair :
              (completeGraphCutIncidenceVector T (succPairEdge u0 u hu0u) +
                  completeGraphCutIncidenceVector T (succPairEdge u0 u hu0u) - 1) *
                completeGraphCutIncidenceVector W (succPairEdge u0 u hu0u) =
              completeGraphCutIncidenceVector T (succPairEdge u0 u hu0u) *
                completeGraphCutIncidenceVector T (succPairEdge u0 u hu0u) := by
            simpa [coeff, hpairTS] using hedge (succPairEdge u0 u hu0u)
          exact zeroOne_tight_eq_of_agree hpairT01 htight_pair
        rw [incidenceVector_apply_succPair_eq_of_root_values W hu0u] at hpairWT
        rw [incidenceVector_apply_succPair_eq_of_root_values T hu0u] at hpairWT
        exact zeroOne_eq_of_xor_eq (hT01 u0) (hW01 u) (hT01 u) hu0W hpairWT

/-- For two distinct endpoint cut vectors, any cut-incidence vector attaining the
separator bound equals one of those endpoints. -/
lemma tightIncidenceVector_eq_left_or_right {n : ℕ}
    (S T W : Finset (Fin (n + 1)))
    (hxy : completeGraphCutIncidenceVector S ≠ completeGraphCutIncidenceVector T)
    (htight :
      functional S T (completeGraphCutIncidenceVector W) =
        ∑ e, completeGraphCutIncidenceVector S e * completeGraphCutIncidenceVector T e) :
    completeGraphCutIncidenceVector W = completeGraphCutIncidenceVector S ∨ completeGraphCutIncidenceVector W = completeGraphCutIncidenceVector T := by
  -- The edgewise equalities determine the root pattern, which determines the full cut vector.
  have hedge := tight_edgewise S T W htight
  rcases tightRootPattern_eq_left_or_right S T W hxy hedge with hroot | hroot
  · left
    exact incidenceVector_eq_of_root_values_eq W S hroot
  · right
    exact incidenceVector_eq_of_root_values_eq W T hroot

/-- When the endpoint cut vectors are distinct, every point of the
separator equality face lies on the segment between them. -/
private lemma equalitySet_subset_segment {n : ℕ} (S T : Finset (Fin (n + 1)))
    (hxy : completeGraphCutIncidenceVector S ≠ completeGraphCutIncidenceVector T) :
    let l := functional S T
    let β := ∑ e, completeGraphCutIncidenceVector S e * completeGraphCutIncidenceVector T e
    {z : complete_graph_edges (n + 1) → ℝ | z ∈ polytope (n + 1) ∧ l z = β} ⊆
      segment ℝ (completeGraphCutIncidenceVector S) (completeGraphCutIncidenceVector T) := by
  classical
  intro l β z hz
  rcases hz with ⟨hzP, hzEq⟩
  rcases
    (show l (completeGraphCutIncidenceVector S) = β ∧
        l (completeGraphCutIncidenceVector T) = β ∧
        ∀ x ∈ polytope (n + 1), l x ≤ β by
      simpa [l, β] using valid_and_endpoint_tight (n := n + 1) S T) with
    ⟨hSβ, hTβ, hvalid⟩
  let cuts : Finset (complete_graph_edges (n + 1) → ℝ) :=
    Finset.univ.image (fun W : Finset (Fin (n + 1)) ↦ completeGraphCutIncidenceVector W)
  have hzHull : z ∈ convexHull ℝ (cuts : Set (complete_graph_edges (n + 1) → ℝ)) := by
    simpa [cuts, polytope, vertices] using hzP
  rcases (Finset.mem_convexHull (R := ℝ) (s := cuts) (x := z)).1 hzHull with
    ⟨w, hw_nonneg, hw_sum, hw_center⟩
  have havg :
      ∑ v ∈ cuts, w v * l v = β := by
    -- The separator value of the barycenter equals the barycenter of the separator values.
    calc
      ∑ v ∈ cuts, w v * l v = ∑ v ∈ cuts, l (w v • v) := by
            refine Finset.sum_congr rfl ?_
            intro v hv
            simp
      _ = l (∑ v ∈ cuts, w v • v) := by simp
      _ = l (cuts.centerMass w id) := by
            congr 1
            symm
            exact cuts.centerMass_eq_of_sum_1 (w := w) (z := id) hw_sum
      _ = β := by rw [hw_center, hzEq]
  have hpositive_tight :
      ∀ v ∈ cuts, w v ≠ 0 → l v = β := by
    refine _root_.eq_of_weighted_sum_eq_of_nonneg_of_le cuts w l β hw_nonneg hw_sum ?_ havg
    intro v hv
    apply hvalid v
    rw [polytope]
    apply subset_convexHull ℝ (vertices (n + 1))
    simpa [cuts, vertices] using hv
  have hsupport_segment :
      cuts.centerMass w id ∈ segment ℝ (completeGraphCutIncidenceVector S) (completeGraphCutIncidenceVector T) := by
    -- Every positive-weight cut generator is classified as one of the two endpoints.
    refine Finset.centerMass_mem_segment_of_nonzero_weight
      (t := cuts) (w := w) (z := id) hw_nonneg hw_sum ?_
    intro v hv hvw
    have hvTight : l v = β := hpositive_tight v hv hvw
    have hvVertex : v ∈ vertices (n + 1) := by
      simpa [cuts, vertices] using hv
    rcases hvVertex with ⟨W, rfl⟩
    exact tightIncidenceVector_eq_left_or_right S T W hxy hvTight
  exact hw_center ▸ hsupport_segment

end Separator

/-- Any two distinct cut vertices of the cut polytope of the complete graph on `Fin n` determine an edge of the cut polytope. -/
theorem segment_isEdgeOf
    {n : ℕ} {x y : complete_graph_edges n → ℝ}
    (hx : x ∈ vertices n) (hy : y ∈ vertices n) (hxy : x ≠ y) :
    IsEdgeOf (polytope n) (segment ℝ x y) := by
  rcases hx with ⟨S, rfl⟩
  rcases hy with ⟨T, rfl⟩
  cases n with
  | zero =>
      -- In dimension zero there are no edges, so all cut-incidence vectors coincide.
      exact False.elim <| hxy <| by
        ext e
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | h u _ =>
            exact Fin.elim0 u
  | succ n =>
      let l := Separator.functional S T
      let β := ∑ e, completeGraphCutIncidenceVector S e * completeGraphCutIncidenceVector T e
      let F : Set (complete_graph_edges (n + 1) → ℝ) :=
        {z | z ∈ polytope (n + 1) ∧ l z = β}
      rcases
        (show l (completeGraphCutIncidenceVector S) = β ∧
            l (completeGraphCutIncidenceVector T) = β ∧
            ∀ z ∈ polytope (n + 1), l z ≤ β by
          simpa [l, β] using Separator.valid_and_endpoint_tight (n := n + 1) S T) with
        ⟨hSβ, hTβ, hvalid⟩
      have hSPoly : completeGraphCutIncidenceVector S ∈ polytope (n + 1) := by
        rw [polytope]
        exact subset_convexHull ℝ (vertices (n + 1)) ⟨S, rfl⟩
      have hTPoly : completeGraphCutIncidenceVector T ∈ polytope (n + 1) := by
        rw [polytope]
        exact subset_convexHull ℝ (vertices (n + 1)) ⟨T, rfl⟩
      have hF_subset :
          F ⊆ segment ℝ (completeGraphCutIncidenceVector S) (completeGraphCutIncidenceVector T) := by
        simpa [F, l, β] using Separator.equalitySet_subset_segment (n := n) S T hxy
      have hF_convex : Convex ℝ F := by
        -- The equality slice is the intersection of the convex polytope with a convex hyperplane.
        simpa [F, Set.ofPred_and] using
          (show Convex ℝ
              (polytope (n + 1) ∩ {z : complete_graph_edges (n + 1) → ℝ | l z = β}) by
            refine (by
              rw [polytope]
              exact (convex_convexHull ℝ (vertices (n + 1))).inter
                (convex_hyperplane
                  (f := fun z : complete_graph_edges (n + 1) → ℝ ↦ l z)
                  (by
                    refine IsLinearMap.mk ?_ ?_
                    · intro z w
                      simp
                    · intro c z
                      simp)
                  β)))
      have hsegment_subset_F :
          segment ℝ (completeGraphCutIncidenceVector S) (completeGraphCutIncidenceVector T) ⊆ F := by
        refine hF_convex.segment_subset ?_ ?_
        · exact ⟨hSPoly, hSβ⟩
        · exact ⟨hTPoly, hTβ⟩
      have hF_eq_segment :
          F = segment ℝ (completeGraphCutIncidenceVector S) (completeGraphCutIncidenceVector T) :=
        Set.Subset.antisymm hF_subset hsegment_subset_F
      have hF_toExposed :
          F = l.toExposed (polytope (n + 1)) := by
        simpa [F] using ContinuousLinearMap.eq_set_eq_toExposed_of_mem hvalid hSPoly hSβ
      have hF_exposed : IsExposed ℝ (polytope (n + 1)) F := by
        rw [hF_toExposed]
        exact ContinuousLinearMap.toExposed.isExposed
      have hExtreme :
          IsExtreme ℝ (polytope (n + 1))
            (segment ℝ (completeGraphCutIncidenceVector S) (completeGraphCutIncidenceVector T)) := by
        simpa [hF_eq_segment] using hF_exposed.isExtreme
      exact (IsEdgeOf.segment_iff hxy).2 hExtreme

/-- Distinct cut vertices are adjacent in the skeleton of the cut polytope. -/
theorem adj_skeleton
    {n : ℕ} {x y : complete_graph_edges n → ℝ}
    (hx : x ∈ vertices n) (hy : y ∈ vertices n) (hxy : x ≠ y) :
    (Set.polytopeSkeleton (polytope n)).Adj
      ⟨x, vertices_subset_extremePoints n hx⟩
      ⟨y, vertices_subset_extremePoints n hy⟩ := by
  rw [Set.polytopeSkeleton_adj_iff]
  exact
    ⟨by simpa using hxy,
      segment_isEdgeOf hx hy hxy⟩

end CompleteGraphCut
