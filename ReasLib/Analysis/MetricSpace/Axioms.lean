/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Topology.MetricSpace.Basic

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

/-- Pulling a distance back along an injective map preserves the metric laws. -/
def comap {X Y : Type*} {d : Y → Y → ℝ} (hd : MetricAxioms d)
    (f : X → Y) (hf : Function.Injective f) : MetricAxioms (fun x y => d (f x) (f y)) where
  eq_zero_iff x y := (hd.eq_zero_iff (f x) (f y)).trans hf.eq_iff
  comm x y := hd.comm (f x) (f y)
  triangle x y z := hd.triangle (f x) (f y) (f z)
  nonneg x y := hd.nonneg (f x) (f y)

end MetricAxioms

end
