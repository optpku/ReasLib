/-
Copyright (c) 2023 Wanyi He, Chenyi Li, Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanyi He, Chenyi Li, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/
/- Subdifferential API; see docs/subdifferential.md for representation and topology conventions. -/
module
public import ReasLib.Analysis.Convex.Subdifferential.Within.Defs
public import ReasLib.Topology.Order.Epigraph
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Existence of subgradients within a set

A real-valued convex function on a set has a continuous linear support at
any interior point where the function is continuous. The proof separates
the graph point from the interior of the restricted epigraph and uses
continuity at the base point to obtain a positive vertical coefficient.
-/

@[expose] public section

noncomputable section
open Set Filter

/-- A convex function continuous at an interior domain point has a continuous linear support there.
Only pointwise continuity is required, and the ambient seminorm need not separate points. -/
theorem ConvexOn.subdifferentialWithinAt_nonempty {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {s : Set E} {x : E}
    (hf : ConvexOn ℝ s f) (hc : ContinuousAt f x) (hx : x∈interior s) :
    (subdifferentialWithinAt f s x).Nonempty := by
  let A : Set (E×ℝ) := {p | p.1∈s ∧ f p.1≤p.2}
  have hA : Convex ℝ A := hf.convex_epigraph
  have hgraph : (x,f x)∈frontier A := mem_frontier_epigraph (interior_subset hx)
  obtain ⟨φ,hφ⟩ := geometric_hahn_banach_point_open hA.interior isOpen_interior hgraph.2
  let u : ℝ := φ (0,1)
  let v : StrongDual ℝ E := φ.comp (ContinuousLinearMap.inl ℝ E ℝ)
  have hsplit (p : E×ℝ) : φ p = v p.1 + u*p.2 := by
    have he : p=(p.1,0)+p.2 • ((0:E),(1:ℝ)) := by simp
    calc
      φ p = φ ((p.1,0)+p.2 • ((0:E),(1:ℝ))) := congrArg φ he
      _ = φ (p.1,0)+p.2*φ (0,1) := by rw [map_add,map_smul]; rfl
      _ = v p.1+u*p.2 := by
        change φ (p.1,0)+p.2*φ (0,1) = φ (p.1,0)+φ (0,1)*p.2
        ring
  have hi : (x,f x+1)∈interior A :=
    mem_interior_epigraph_of_continuousAt hc hx (by linarith)
  have hu : 0<u := by
    have h := hφ _ hi
    rw [hsplit,hsplit] at h
    dsimp at h
    linarith
  have hclosed : IsClosed {p : E×ℝ | φ (x,f x)≤φ p} :=
    isClosed_le continuous_const φ.continuous
  have hhalf : closure (interior A) ⊆ {p : E×ℝ | φ (x,f x)≤φ p} :=
    closure_minimal (fun p hp ↦ (hφ p hp).le) hclosed
  rw [hA.closure_interior_eq_closure_of_nonempty_interior ⟨_,hi⟩] at hhalf
  let g : StrongDual ℝ E := -(1/u) • v
  refine ⟨g, ?_⟩
  change ∀ y∈s, f x+g (y-x)≤f y
  intro y hy
  have h := hhalf (subset_closure (show (y,f y)∈A from ⟨hy,le_rfl⟩))
  change φ (x,f x)≤φ (y,f y) at h
  rw [hsplit,hsplit] at h
  dsimp at h
  have hdiv : (v x-v y)/u ≤ f y-f x := (div_le_iff₀ hu).mpr (by linarith)
  have he : g (y-x)=(v x-v y)/u := by
    simp only [g,smul_apply,smul_eq_mul,map_sub]
    ring
  rw [he]
  linarith
