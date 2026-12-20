/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.MetricSpace.Lipschitz
public import ReasLib.Analysis.Convex.SubdifferentialBounded
public import ReasLib.Lean.PrivateAccess
public import ReasLib.Analysis.Convex.Subdifferential.Within.Defs
public import ReasLib.Analysis.Convex.Subdifferential.Within.Real

/-!
# Global Lipschitz bounds and subgradient norms

For a real-valued function on a real normed space, a global Lipschitz bound
controls the operator norm of every continuous-dual subgradient. Conversely,
if a subgradient exists at every point and their norms are uniformly bounded,
the same constant is a global Lipschitz bound. Both estimates include the case
of a zero bound.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 3.
-/

@[expose] public section

section
noncomputable section

/- Continuous linear supports with a common norm bound imply a global Lipschitz bound.
Only existence of supports is needed; convexity, completeness and finite dimension are not
separate assumptions. The bound may be zero. -/
theorem lipschitzWith_of_subdifferentialAt_norm_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {G : NNReal}
    (hex : ∀ x, (subdifferentialAt f x).Nonempty)
    (hbound : ∀ ⦃x⦄ ⦃p : StrongDual ℝ E⦄, p ∈ subdifferentialAt f x → ‖p‖ ≤ G) :
    LipschitzWith G f := by
  apply LipschitzWith.of_le_add_mul G
  intro x y
  obtain ⟨p,hp⟩ := hex x
  have hs : f x+p (y-x) ≤ f y := by
    rw [←subdifferentialWithinAt_univ] at hp
    exact hp y (Set.mem_univ y)
  have hn : p (x-y) ≤ (G:ℝ)*dist x y := calc
    p (x-y) ≤ ‖p (x-y)‖ := le_abs_self _
    _ ≤ ‖p‖*‖x-y‖ := p.le_opNorm _
    _ ≤ (G:ℝ)*dist x y := by
      simpa only [dist_eq_norm] using mul_le_mul_of_nonneg_right (hbound hp) (norm_nonneg (x-y))
  have hneg : p (y-x) = -p (x-y) := by rw [←neg_sub x y,map_neg]
  rw [hneg] at hs
  linarith


/- A global Lipschitz bound controls every continuous-dual support of a real
function. Neither convexity nor completeness is required, and the bound may be zero. -/
theorem LipschitzWith.norm_le_of_mem_subdifferentialAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {G : NNReal}
    (h : LipschitzWith G f) {x : E} {p : StrongDual ℝ E}
    (hp : p∈subdifferentialAt f x) : ‖p‖≤G := by
  have hLip : LipschitzOnWith G (fun y => (f.toEReal y).toReal) (closure (Set.univ : Set E)) := by
    simpa [Function.toEReal] using h.lipschitzOnWith (s:=Set.univ)
  have hb := strongDualSubdifferential_subset_closedBall_of_lipschitzOnWith_closure
    (f:=f.toEReal) (U:=Set.univ) (L:=G) (by intro y hy; simp [Function.toEReal])
    isOpen_univ (by simp [effective_domain,Function.toEReal]) hLip (x:=x) (Set.mem_univ x) hp
  simpa only [Metric.mem_closedBall,dist_zero_right] using hb
