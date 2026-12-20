/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.Order.Real
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.Choose
import Mathlib.Topology.Order.Compact
import ReasLib.Analysis.Normed.CompactFiber

/-!
# Uniform positivity near a compact slice

A real-valued function on `ℝ × Θ` that is continuous at every point of the zero
slice and strictly positive there has a positive lower bound on a common interval
around zero, uniformly over the nonempty compact base `Θ`. A nonempty finite
family of such functions shares one lower bound and one interval. The module
also provides versions for jointly continuous functions.
-/

public section

open Filter
open scoped Topology

namespace CompactUniformPositivity

/-- Pointwise continuity at every compact base point and strict positivity on
that slice yield one positive lower bound on a common scalar neighborhood. -/
theorem exists_pos_le_near_zero
    {Θ : Type*} [UniformSpace Θ] [CompactSpace Θ]
    (f : ℝ → Θ → ℝ)
    (hf : ∀ θ, ContinuousAt (fun p : ℝ × Θ ↦ f p.1 p.2) (0, θ))
    (hne : Nonempty Θ) (hpos : ∀ θ, 0 < f 0 θ) :
    ∃ m > 0, ∃ δ > 0, ∀ θ ε, |ε| < δ → m ≤ f ε θ := by
  have hbase : Continuous (f 0) := by
    apply continuous_iff_continuousAt.mpr
    intro θ
    have hslice : ContinuousAt (fun θ' : Θ ↦ ((0 : ℝ), θ')) θ :=
      continuousAt_const.prodMk continuousAt_id
    have hcomp := (hf θ).comp hslice
    simpa only [Function.comp_def] using hcomp
  have huniv_nonempty : (Set.univ : Set Θ).Nonempty := by
    rcases hne with ⟨θ⟩
    exact ⟨θ, Set.mem_univ _⟩
  obtain ⟨p₀, _, hmin⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set Θ)).exists_isMinOn
      huniv_nonempty hbase.continuousOn
  have ha : 0 < f 0 p₀ := hpos p₀
  let c : ℝ := f 0 p₀ / 2
  have hc : 0 < c := by
    dsimp only [c]
    exact half_pos ha
  have hlocal : ∀ θ ∈ (Set.univ : Set Θ), ∀ᶠ z : ℝ × Θ in 𝓝 (0, θ),
      c < f z.1 z.2 := by
    intro θ hθ
    have hbaseMin : f 0 p₀ ≤ f 0 θ := hmin hθ
    have hthreshold : c < f 0 θ := (half_lt_self ha).trans_le hbaseMin
    exact (hf θ).eventually (Ioi_mem_nhds hthreshold)
  obtain ⟨δ, hδ, hbound⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set Θ)).exists_pos_forall_of_eventually_nhds_zero
      (P := fun ε θ ↦ c < f ε θ) hlocal
  refine ⟨c, hc, δ, hδ, ?_⟩
  intro θ ε hε
  exact (hbound θ (Set.mem_univ θ) ε (by simpa only [Real.norm_eq_abs] using hε)).le

/-- A finite family of real-valued functions, pointwise continuous and strictly positive
along the zero slice of a compact base, shares one positive lower bound on a
common scalar neighborhood. -/
theorem exists_pos_le_near_zero_finite
    {Θ ι : Type*} [UniformSpace Θ] [CompactSpace Θ] [Finite ι]
    (f : ℝ → Θ → ι → ℝ)
    (hf : ∀ θ i, ContinuousAt (fun p : ℝ × Θ ↦ f p.1 p.2 i) (0, θ))
    (hneΘ : Nonempty Θ) (hneι : Nonempty ι)
    (hpos : ∀ θ i, 0 < f 0 θ i) :
    ∃ m > 0, ∃ δ > 0, ∀ θ i ε, |ε| < δ → m ≤ f ε θ i := by
  classical
  let ιF : Fintype ι := Fintype.ofFinite ι
  let univι : Finset ι := @Finset.univ ι ιF
  have hι : univι.Nonempty := by
    rcases hneι with ⟨i⟩
    have hi : i ∈ univι := by
      simp [univι]
    exact ⟨i, hi⟩
  choose m hm δ hδ hbound using fun i ↦
    exists_pos_le_near_zero
      (fun ε θ ↦ f ε θ i) (fun θ ↦ hf θ i) hneΘ (fun θ ↦ hpos θ i)
  let m₀ : ℝ := univι.inf' hι m
  let δ₀ : ℝ := univι.inf' hι δ
  have hm₀ : 0 < m₀ := by
    dsimp only [m₀]
    exact (Finset.lt_inf'_iff _).2 (fun i _ ↦ hm i)
  have hδ₀ : 0 < δ₀ := by
    dsimp only [δ₀]
    exact (Finset.lt_inf'_iff _).2 (fun i _ ↦ hδ i)
  refine ⟨m₀, hm₀, δ₀, hδ₀, ?_⟩
  intro θ i ε hε
  have hi : i ∈ univι := by
    simp [univι]
  have hδi : δ₀ ≤ δ i := Finset.inf'_le _ hi
  have hmi : m₀ ≤ m i := Finset.inf'_le _ hi
  have hεi : |ε| < δ i := lt_of_lt_of_le hε hδi
  exact hmi.trans (hbound i θ ε hεi)

/-- A jointly continuous real-valued family that is strictly positive at parameter zero
on a nonempty compact base has one positive lower bound on a common scalar neighborhood
of zero. -/
theorem exists_pos_le_near_zero_of_continuous
    {Θ : Type*} [UniformSpace Θ] [CompactSpace Θ]
    (f : ℝ → Θ → ℝ)
    (hf : Continuous (fun p : ℝ × Θ ↦ f p.1 p.2))
    (hne : Nonempty Θ) (hpos : ∀ θ, 0 < f 0 θ) :
    ∃ m > 0, ∃ δ > 0, ∀ θ ε, |ε| < δ → m ≤ f ε θ :=
  exists_pos_le_near_zero f (fun _ ↦ hf.continuousAt) hne hpos

/-- A nonempty finite collection of jointly continuous real-valued families that are strictly
positive at parameter zero on a nonempty compact base shares one positive lower bound
and one common scalar neighborhood of zero. -/
theorem exists_pos_le_near_zero_finite_of_continuous
    {Θ ι : Type*} [UniformSpace Θ] [CompactSpace Θ] [Finite ι]
    (f : ℝ → Θ → ι → ℝ)
    (hf : ∀ i, Continuous (fun p : ℝ × Θ ↦ f p.1 p.2 i))
    (hneΘ : Nonempty Θ) (hneι : Nonempty ι)
    (hpos : ∀ θ i, 0 < f 0 θ i) :
    ∃ m > 0, ∃ δ > 0, ∀ θ i ε, |ε| < δ → m ≤ f ε θ i :=
  exists_pos_le_near_zero_finite f (fun _ i ↦ (hf i).continuousAt) hneΘ hneι hpos

end CompactUniformPositivity
