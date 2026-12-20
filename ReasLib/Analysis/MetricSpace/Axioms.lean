/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.MetricSpace.Basic

/-!
# Axioms for a real-valued distance

`MetricAxioms` records nonnegativity, symmetry, the triangle inequality, and
the condition that distance vanishes exactly on the diagonal. The axioms
are also expressed using strict positivity off the diagonal. Pulling back
a distance along an injective map preserves the axioms, and a function
satisfies them exactly when it is the distance of a metric space structure.

## References

* Terence Tao, *Analysis II* (2022), Chapter 1.
* Jiří Lebl, *Basic Analysis I: Introduction to Real Analysis, Volume I* (2025), Chapter 7.
* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 15.
-/

@[expose] public section

/-- The four metric laws for an explicit real-valued distance function. -/
structure MetricAxioms {X : Type*} (d : X → X → ℝ) : Prop where
  eq_zero_iff : ∀ x y, d x y = 0 ↔ x = y
  comm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z
  nonneg : ∀ x y, 0 ≤ d x y


namespace MetricAxioms

/-- The zero-distance separation law is equivalent to zero self-distance together with separation. -/
lemma zero_iff {X : Type*} {d : X → X → ℝ} :
    ((∀ x, d x x = 0) ∧ (∀ x y, d x y = 0 → x = y)) ↔
      (∀ x y, d x y = 0 ↔ x = y) := by
  constructor
  · rintro ⟨hself, himp⟩ x y
    exact ⟨himp x y, fun h => h ▸ hself x⟩
  · intro h
    exact ⟨fun x => (h x x).2 rfl, fun x y => (h x y).1⟩

/-- The distance of a metric space satisfies the four explicit metric laws. -/
lemma dist {X : Type*} [MetricSpace X] :
    MetricAxioms (fun x y : X => Dist.dist x y) := by
  refine
    { eq_zero_iff := ?_
      comm := ?_
      triangle := ?_
      nonneg := ?_ }
  · intro x y
    simp
  · intro x y
    simpa using (dist_comm x y)
  · intro x y z
    simpa using (dist_triangle x y z)
  · intro x y
    simp

/-- A distance satisfying the metric laws vanishes on the diagonal. -/
lemma self {X : Type*} {d : X → X → ℝ} (h : MetricAxioms d) (x : X) :
    d x x = 0 := by
  exact (h.eq_zero_iff x x).2 rfl

/-- Distinct points have positive distance under the metric laws. -/
lemma pos {X : Type*} {d : X → X → ℝ} (h : MetricAxioms d) {x y : X}
    (hxy : x ≠ y) : 0 < d x y :=
  lt_of_le_of_ne (h.nonneg x y) (Ne.symm fun hz => hxy ((h.eq_zero_iff x y).1 hz))

/-- The metric laws are equivalent to strict positivity off the diagonal, zero
self-distance, symmetry, and the triangle inequality. -/
theorem iff_pos_offDiag {X : Type*} (d : X → X → ℝ) :
    MetricAxioms d ↔
      (∀ x y, x ≠ y → 0 < d x y) ∧ (∀ x, d x x = 0) ∧
        (∀ x y, d x y = d y x) ∧ ∀ x y z, d x z ≤ d x y + d y z := by
  constructor
  · intro h
    exact ⟨fun _ _ hxy => h.pos hxy, h.self, h.comm, h.triangle⟩
  · rintro ⟨hpos, hself, hcomm, htri⟩
    refine ⟨?_, hcomm, htri, ?_⟩
    · refine MetricAxioms.zero_iff.mp ⟨hself, ?_⟩
      intro x y hz
      by_contra hne
      exact (ne_of_gt (hpos x y hne)) hz
    · intro x y
      by_cases hxy : x = y
      · subst y
        rw [hself]
      · exact (hpos x y hxy).le

/-- Pulling a distance back along an injective map preserves the metric laws. -/
def comap {X Y : Type*} {d : Y → Y → ℝ} (hd : MetricAxioms d)
    (f : X → Y) (hf : Function.Injective f) : MetricAxioms (fun x y => d (f x) (f y)) where
  eq_zero_iff x y := (hd.eq_zero_iff (f x) (f y)).trans hf.eq_iff
  comm x y := hd.comm (f x) (f y)
  triangle x y z := hd.triangle (f x) (f y) (f z)
  nonneg x y := hd.nonneg (f x) (f y)

/-- A distance satisfying the four metric laws defines an explicit metric space. -/
@[implicit_reducible]
def toMetricSpace {X : Type*} {d : X → X → ℝ} (h : MetricAxioms d) : MetricSpace X where
  dist := d
  dist_self := h.self
  dist_comm := h.comm
  dist_triangle := h.triangle
  eq_of_dist_eq_zero := (h.eq_zero_iff _ _).mp

/-- The metric reconstructed from the four laws has the prescribed distance function. -/
theorem toMetricSpace_dist {X : Type*} {d : X → X → ℝ} (h : MetricAxioms d) :
    h.toMetricSpace.dist = d := rfl

/-- The four metric laws hold exactly when a metric space has the prescribed distance. -/
theorem iff_exists_metricSpace {X : Type*} (d : X → X → ℝ) :
    MetricAxioms d ↔ ∃ inst : MetricSpace X, inst.dist = d := by
  constructor
  · intro h
    exact ⟨h.toMetricSpace, h.toMetricSpace_dist⟩
  · rintro ⟨inst, hdist⟩
    rw [← hdist]
    exact @MetricAxioms.dist X inst

end MetricAxioms

end
