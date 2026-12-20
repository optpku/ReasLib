/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Min Cui, Qiming Dai, Shu Miao, Wanli Ma, Yi Yuan, Zichen Wang, Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.MetricSpace.Basic

/-!
# The sum metric on a product

`prodSumDist` adds the distances in the two coordinates of a product. It is
symmetric, satisfies the triangle inequality, and vanishes exactly when both
coordinates agree. `prodSumMetricSpace` packages these facts as a metric
space structure on the product.

## References

* Terence Tao, *Analysis II*, Chapter 2, Section 2.2.
-/

/-- Sum distance on a product of metric spaces:
`d((x,y),(x',y')) = dist x x' + dist y y'`. -/
@[expose] public def prodSumDist (X Y : Type*) [MetricSpace X] [MetricSpace Y] :
    (X × Y) → (X × Y) → ℝ :=
  fun p q => dist p.1 q.1 + dist p.2 q.2

/-- The product sum distance is the sum of the two coordinate distances. -/
public theorem prodSumDist_apply (X Y : Type*) [MetricSpace X] [MetricSpace Y]
    (p q : X × Y) : prodSumDist X Y p q = dist p.1 q.1 + dist p.2 q.2 := rfl

/-- The product sum distance of a point from itself is zero. -/
public lemma prodSumDist_self (X Y : Type*)
    [MetricSpace X] [MetricSpace Y] :
    ∀ p : X × Y, prodSumDist (X:=X) (Y:=Y) p p = 0 := by
  intro p
  simp [prodSumDist]

/-- The product sum distance is symmetric. -/
public lemma prodSumDist_comm (X Y : Type*)
    [MetricSpace X] [MetricSpace Y] :
    ∀ p q : X × Y,
      prodSumDist (X:=X) (Y:=Y) p q = prodSumDist (X:=X) (Y:=Y) q p := by
  intro p q
  simp [prodSumDist, dist_comm]

/-- The product sum distance satisfies the triangle inequality. -/
public lemma prodSumDist_triangle (X Y : Type*)
    [MetricSpace X] [MetricSpace Y] :
    ∀ p q r : X × Y,
      prodSumDist (X:=X) (Y:=Y) p r ≤
        prodSumDist (X:=X) (Y:=Y) p q + prodSumDist (X:=X) (Y:=Y) q r := by
  intro p q r
  have hx : dist p.1 r.1 ≤ dist p.1 q.1 + dist q.1 r.1 := dist_triangle _ _ _
  have hy : dist p.2 r.2 ≤ dist p.2 q.2 + dist q.2 r.2 := dist_triangle _ _ _
  have hsum :
      dist p.1 r.1 + dist p.2 r.2 ≤
        (dist p.1 q.1 + dist q.1 r.1) + (dist p.2 q.2 + dist q.2 r.2) :=
    add_le_add hx hy
  simpa [prodSumDist, add_assoc, add_left_comm, add_comm] using hsum

/-- Two points whose product sum distance is zero are equal. -/
public lemma eq_of_prodSumDist_eq_zero (X Y : Type*)
    [MetricSpace X] [MetricSpace Y] :
    ∀ {p q : X × Y},
      prodSumDist (X:=X) (Y:=Y) p q = 0 → p = q := by
  intro p q h
  have h' : dist p.1 q.1 + dist p.2 q.2 = 0 := by
    simpa [prodSumDist] using h
  have hx_nonneg : 0 ≤ dist p.1 q.1 := dist_nonneg
  have hy_nonneg : 0 ≤ dist p.2 q.2 := dist_nonneg
  have hx_le' : dist p.1 q.1 ≤ dist p.1 q.1 + dist p.2 q.2 := by
    exact le_add_of_nonneg_right hy_nonneg
  have hx_le : dist p.1 q.1 ≤ 0 := by
    simpa [h'] using hx_le'
  have hy_le' : dist p.2 q.2 ≤ dist p.1 q.1 + dist p.2 q.2 := by
    exact le_add_of_nonneg_left hx_nonneg
  have hy_le : dist p.2 q.2 ≤ 0 := by
    simpa [h'] using hy_le'
  have hx : dist p.1 q.1 = 0 := by
    exact le_antisymm hx_le hx_nonneg
  have hy : dist p.2 q.2 = 0 := by
    exact le_antisymm hy_le hy_nonneg
  have hx' : p.1 = q.1 := by
    exact eq_of_dist_eq_zero hx
  have hy' : p.2 = q.2 := by
    exact eq_of_dist_eq_zero hy
  exact Prod.ext hx' hy'

/-- The metric on a product whose distance is the sum of the coordinate distances. -/
@[expose, implicit_reducible] public def prodSumMetricSpace (X Y : Type*) [MetricSpace X] [MetricSpace Y] :
    MetricSpace (X × Y) :=
    { dist := prodSumDist (X:=X) (Y:=Y),
      dist_self := prodSumDist_self (X:=X) (Y:=Y),
      dist_comm := prodSumDist_comm (X:=X) (Y:=Y),
      dist_triangle := prodSumDist_triangle (X:=X) (Y:=Y),
      eq_of_dist_eq_zero :=
        eq_of_prodSumDist_eq_zero (X:=X) (Y:=Y) }

/-- The distance of the explicit product sum metric is the product sum distance. -/
public theorem prodSumMetricSpace_dist (X Y : Type*) [MetricSpace X] [MetricSpace Y] :
    (prodSumMetricSpace X Y).dist = prodSumDist X Y := rfl

/-- The sum of the coordinate distances is the distance of a metric on the raw product. -/
public theorem metricSpace_prod_sum_dist (X Y : Type*) [MetricSpace X] [MetricSpace Y] :
    ∃ m : MetricSpace (X × Y), m.dist = prodSumDist (X:=X) (Y:=Y) := by
  exact ⟨prodSumMetricSpace X Y, prodSumMetricSpace_dist X Y⟩
