module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Order.Filter.Extr
public import Mathlib.Tactic.FunProp
public import Mathlib.Topology.Order.LeftRightNhds
public import ReasLib.Analysis.Optimization.FeasibleSet

/-!
The basic inequality, dual projected-subgradient, and simplex feasible sets are re-exported
from the canonical analysis module. This module adds the feasible-ray theorem for affine
constraints and finitely many strict inequalities.
-/

@[expose] public section

section AffineFeasibleRay

open Set Filter
open scoped Topology

/- A finite family of strict inequalities stays positive along a sufficiently short ray.
The affine equalities and active inequalities need no continuity assumptions. -/
theorem exists_pos_forall_mem_feasible_ray
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι κ η : Type*} [Finite η] {s : Set E} {x v : E}
    (a : ι → E →ᵃ[ℝ] ℝ) (c : κ → E →ᵃ[ℝ] ℝ) (g : η → E → ℝ)
    (hs : s ∈ 𝓝 x)
    (he : ∀ i, a i x = 0) (hev : ∀ i, (a i).linear v = 0)
    (ha : ∀ j, c j x = 0) (hav : ∀ j, 0 ≤ (c j).linear v)
    (hg : ∀ j, ContinuousAt (g j) x) (hpos : ∀ j, 0 < g j x) :
    ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) δ,
      x + t • v ∈ s ∧ (∀ i, a i (x + t • v) = 0) ∧
        (∀ j, 0 ≤ c j (x + t • v)) ∧ ∀ j, 0 < g j (x + t • v) := by
  have hray : ContinuousAt (fun t : ℝ ↦ x + t • v) 0 := by fun_prop
  have hdom : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ s := by
    exact hray.tendsto (by simpa using hs)
  have hstrict : ∀ᶠ t : ℝ in 𝓝 0, ∀ j, 0 < g j (x + t • v) := by
    rw [Filter.eventually_all]
    intro j
    have ht : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 0) (𝓝 x) := by
      simpa using hray.tendsto
    exact ((hg j).tendsto.comp ht).eventually_const_lt (hpos j)
  obtain ⟨δ, hδ, hsegment⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (show {t : ℝ | x + t • v ∈ s ∧ ∀ j, 0 < g j (x + t • v)} ∈ 𝓝[≥] 0 from
      mem_nhdsWithin_of_mem_nhds (hdom.and hstrict))
  have hformula (f : E →ᵃ[ℝ] ℝ) (t : ℝ) :
      f (x + t • v) = t * f.linear v + f x := by
    calc
      f (x + t • v) = f (t • v +ᵥ x) := by simp only [vadd_eq_add, add_comm]
      _ = f.linear (t • v) + f x := f.map_vadd x (t • v)
      _ = t * f.linear v + f x := by rw [map_smul, smul_eq_mul]
  refine ⟨δ, hδ, ?_⟩
  intro t ht
  obtain ⟨hts, htg⟩ := hsegment ht
  refine ⟨hts, ?_, ?_, htg⟩
  · intro i
    rw [hformula, hev i, he i, mul_zero, add_zero]
  · intro j
    rw [hformula, ha j, add_zero]
    exact mul_nonneg ht.1 (hav j)

end AffineFeasibleRay
