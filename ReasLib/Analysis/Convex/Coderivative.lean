/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.NormalCone.InnerProduct
public import ReasLib.Analysis.InnerProductSpace.ProdL2
public import ReasLib.Set.Graph
import all ReasLib.Analysis.InnerProductSpace.ProdL2

/-!
# Coderivatives of set-valued operators

The coderivative at `(x, y)` sends a vector `v` to all vectors `u` for which
`(u, -v)` is normal to the graph at `(x, y)` in the product inner product.
For an operator with constant value `C`, the coderivative graph is the
product of the negated normal cone to `C` at `y` and the singleton containing
zero. The graph is empty when `y` lies outside `C`.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory
  in Hilbert Spaces* (2nd ed., 2017), Chapter 16.
-/

public section

open scoped InnerProductSpace Pointwise

universe u v

namespace SetValuedOperator

variable {H : Type u} {K : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- The coderivative of a set-valued operator `F` at `(x, y)` sends `v` to the set of all
`u` such that `(u, -v)` belongs to the normal cone to the graph of `F` at `(x, y)`,
using the ℓ² inner product on the product space. -/
@[expose] noncomputable def coderivative (F : SetValuedOperator H K) (x : H) (y : K) :
    SetValuedOperator K H :=
  fun v ↦ {u : H | (u, -v) ∈
    @Set.normalCone (H × K) (L2Prod.normedAddCommGroupToProd H K)
      (L2Prod.innerProductSpaceToProd H K) F.graph (x, y)}

scoped prefix:100 "D*" => coderivative

/-- An element `u` belongs to the coderivative at input `v` exactly when the signed pair
`(u, -v)` is normal to the graph of `F` at `(x, y)` in the ℓ² product geometry. -/
@[simp] theorem mem_coderivative_iff
    (F : SetValuedOperator H K) (x : H) (y : K) (v : K) (u : H) :
    u ∈ coderivative F x y v ↔ (u, -v) ∈
      @Set.normalCone (H × K) (L2Prod.normedAddCommGroupToProd H K)
        (L2Prod.innerProductSpaceToProd H K) F.graph (x, y) :=
  Iff.rfl

/-- For the constant set-valued operator with value `C`, the coderivative at `(x, y)`
has graph `(-Set.normalCone C y) ×ˢ {0}`. The graph is empty when `y ∉ C`. -/
theorem graph_coderivative_const {C : Set K} {x : H} {y : K} :
    (coderivative (fun _ : H ↦ C) x y).graph =
      (-Set.normalCone C y) ×ˢ ({0} : Set H) := by
  have hgraph : graph (fun _ : H ↦ C) = Set.univ ×ˢ C := by
    apply Set.ext
    rintro ⟨a, b⟩
    simp [mem_graph]
  have inner_displacement (z : H × K) (a : H) (b : K) :
      @inner ℝ (H × K) (L2Prod.innerProductSpaceToProd H K).toInner (z - (x, y)) (a, b) =
        ⟪z.1 - x, a⟫_ℝ + ⟪z.2 - y, b⟫_ℝ := by
    change ⟪WithLp.toLp 2 (z.1 - x, z.2 - y), WithLp.toLp 2 (a, b)⟫_ℝ = _
    simp only [WithLp.prod_inner_apply]
  apply Set.ext
  rintro ⟨v, u⟩
  rw [mem_graph, mem_coderivative_iff, hgraph,
    @Set.mem_normalCone_iff (H × K) (L2Prod.normedAddCommGroupToProd H K)
      (L2Prod.innerProductSpaceToProd H K)]
  simp only [Set.mem_prod, Set.mem_univ, true_and, inner_displacement]
  rw [Set.mem_neg, Set.mem_normalCone_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hy, hnormal⟩
    have hu : ‖u‖ ^ 2 ≤ 0 := by
      simpa only [Prod.fst, Prod.snd, add_sub_cancel_left, sub_self, inner_zero_left,
        add_zero, real_inner_self_eq_norm_sq] using hnormal (x + u, y) hy
    have hu_zero : u = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hu (sq_nonneg ‖u‖)))
    refine ⟨⟨hy, fun z hz ↦ ?_⟩, hu_zero⟩
    simpa only [Prod.fst, Prod.snd, sub_self, inner_zero_left, zero_add] using hnormal (x, z) hz
  · rintro ⟨⟨hy, hnormal⟩, rfl⟩
    refine ⟨hy, fun z hz ↦ ?_⟩
    simpa only [inner_zero_right, zero_add] using hnormal z.2 hz

end SetValuedOperator
