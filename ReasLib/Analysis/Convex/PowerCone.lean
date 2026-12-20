/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.DenselyOrdered

/-!
# The scalar power cone

The power cone bounds the absolute value of the third coordinate by
the weighted geometric mean of two nonnegative coordinates. Its
interior is given by positive base coordinates and a strict
geometric-mean bound.

For positive bases this strict bound is equivalent to positivity of
the squared geometric mean minus the squared third coordinate. The
logarithmic barrier subtracts the logarithms of this slack and the two
base coordinates.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Section 5.4.
-/

@[expose] public section

open Set

noncomputable section

namespace PowerCone

/-- The scalar logarithmic power-cone barrier is the negative logarithm of the squared
slack minus the logarithms of the two bases. -/
def logBarrier (α : ℝ) : ((ℝ × ℝ) × ℝ) → ℝ :=
  fun p ↦
    -Real.log
        (Real.rpow p.1.1 (2 * α) * Real.rpow p.1.2 (2 * (1 - α)) - p.2 ^ (2 : ℕ)) -
      Real.log p.1.1 - Real.log p.1.2

/-- The weighted geometric mean of a pair is the product of the real powers of its
coordinates with exponents `α` and `1 - α`. -/
def geometricMean (α : ℝ) (x : ℝ × ℝ) : ℝ :=
  Real.rpow x.1 α * Real.rpow x.2 (1 - α)

/-- At `(x₁, x₂)`, the weighted geometric mean is the product `x₁^α x₂^(1 - α)`. -/
theorem geometricMean_apply (α x₁ x₂ : ℝ) :
    geometricMean α (x₁, x₂) =
      Real.rpow x₁ α * Real.rpow x₂ (1 - α) :=
  rfl

/-- The nonnegative quadrant consists of pairs whose two coordinates are nonnegative. -/
private def nonnegativeQuadrant : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2}

/-- A pair belongs to the nonnegative quadrant exactly when both coordinates are nonnegative. -/
private theorem mem_nonnegativeQuadrant_iff (x₁ x₂ : ℝ) :
    (x₁, x₂) ∈ nonnegativeQuadrant ↔ 0 ≤ x₁ ∧ 0 ≤ x₂ :=
  Iff.rfl

/-- The planar comparison set consists of pairs `(y, z)` with `|z| ≤ y`. -/
private def planarComparison : Set (ℝ × ℝ) :=
  {p | |p.2| ≤ p.1}

/-- Membership in the planar comparison set is exactly the inequality `|z| ≤ y`. -/
private theorem mem_planarComparison_iff (y z : ℝ) :
    (y, z) ∈ planarComparison ↔ |z| ≤ y :=
  Iff.rfl

/-- The scalar power cone consists of triples with nonnegative bases and with the
absolute value of the third coordinate bounded by their weighted geometric mean. -/
def carrier (α : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {p | 0 ≤ p.1.1 ∧ 0 ≤ p.1.2 ∧ |p.2| ≤ geometricMean α p.1}

/-- Membership in the scalar power cone is equivalent to two base nonnegativity
inequalities and the weighted geometric-mean bound. -/
theorem mem_carrier_iff (α x₁ x₂ z : ℝ) :
    ((x₁, x₂), z) ∈ carrier α ↔
      0 ≤ x₁ ∧ 0 ≤ x₂ ∧ |z| ≤ geometricMean α (x₁, x₂) :=
  Iff.rfl

/-- The interior of the nonnegative quadrant consists of pairs with both coordinates positive. -/
private theorem mem_interior_nonnegativeQuadrant_iff (x₁ x₂ : ℝ) :
    (x₁, x₂) ∈ interior nonnegativeQuadrant ↔ 0 < x₁ ∧ 0 < x₂ := by
  have hfst :
      interior {p : ℝ × ℝ | 0 ≤ p.1} = {p : ℝ × ℝ | 0 < p.1} := by
    calc
      interior {p : ℝ × ℝ | 0 ≤ p.1}
          = interior ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Set.Ici (0 : ℝ)) := by
              rfl
      _ = (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' interior (Set.Ici (0 : ℝ)) := by
            symm
            exact
              isOpenMap_fst.preimage_interior_eq_interior_preimage continuous_fst (Set.Ici (0 : ℝ))
      _ = {p : ℝ × ℝ | 0 < p.1} := by
            rw [interior_Ici]
            rfl
  have hsnd :
      interior {p : ℝ × ℝ | 0 ≤ p.2} = {p : ℝ × ℝ | 0 < p.2} := by
    calc
      interior {p : ℝ × ℝ | 0 ≤ p.2}
          = interior ((Prod.snd : ℝ × ℝ → ℝ) ⁻¹' Set.Ici (0 : ℝ)) := by
              rfl
      _ = (Prod.snd : ℝ × ℝ → ℝ) ⁻¹' interior (Set.Ici (0 : ℝ)) := by
            symm
            exact
              isOpenMap_snd.preimage_interior_eq_interior_preimage continuous_snd (Set.Ici (0 : ℝ))
      _ = {p : ℝ × ℝ | 0 < p.2} := by
            rw [interior_Ici]
            rfl
  rw [show nonnegativeQuadrant = {p : ℝ × ℝ | 0 ≤ p.1} ∩ {p : ℝ × ℝ | 0 ≤ p.2} by
      ext p
      rcases p with ⟨y₁, y₂⟩
      simpa [mem_ofPred_eq, Set.mem_inter_iff] using (mem_nonnegativeQuadrant_iff y₁ y₂),
    interior_inter, hfst, hsnd]
  simp [mem_ofPred_eq, Set.mem_inter_iff]

/-- The interior of the planar comparison region `|z| ≤ y` is the strict region `|z| < y`. -/
private theorem mem_interior_planarComparison_iff (y z : ℝ) :
    (y, z) ∈ interior planarComparison ↔ |z| < y := by
  constructor
  · intro hmem
    have hle : |z| ≤ y := (mem_planarComparison_iff y z).1 (interior_subset hmem)
    by_contra hnot
    have heq : |z| = y := le_antisymm hle (le_of_not_gt hnot)
    let γ : ℝ → ℝ × ℝ := fun s ↦ (s, z)
    have hpre : γ ⁻¹' interior planarComparison ∈ nhds y := by
      exact (show Continuous γ by fun_prop).continuousAt.preimage_mem_nhds <|
        IsOpen.mem_nhds isOpen_interior (by simpa [γ] using hmem)
    rcases Metric.mem_nhds_iff.mp hpre with ⟨ε, hε, hεsub⟩
    have hdown : y - ε / 2 ∈ Metric.ball y ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
      linarith
    have hbad : (y - ε / 2, z) ∈ planarComparison :=
      interior_subset (hεsub hdown)
    have hbad' : |z| ≤ y - ε / 2 := (mem_planarComparison_iff (y - ε / 2) z).1 hbad
    rw [heq] at hbad'
    linarith
  · intro hstrict
    let U : Set (ℝ × ℝ) := {p | |p.2| < p.1}
    have hU_open : IsOpen U := by
      exact isOpen_lt continuous_snd.abs continuous_fst
    have hpU : (y, z) ∈ U := by
      simpa [U] using hstrict
    refine mem_interior_iff_mem_nhds.mpr ?_
    refine Filter.mem_of_superset (hU_open.mem_nhds hpU) ?_
    intro p hp
    have hp_strict : |p.2| < p.1 := hp
    exact (mem_planarComparison_iff p.1 p.2).2 hp_strict.le

/-- An interior point of the scalar power cone has positive bases and strict weighted
geometric-mean slack. -/
private theorem strict_of_mem_interior
    {α x τ z : ℝ} (hmem : ((x, τ), z) ∈ interior (carrier α)) :
    0 < x ∧ 0 < τ ∧ |z| < geometricMean α (x, τ) := by
  have hsubset :
      carrier α ⊆ (Prod.fst : ((ℝ × ℝ) × ℝ) → ℝ × ℝ) ⁻¹' nonnegativeQuadrant := by
    intro p hp
    rcases p with ⟨⟨u, v⟩, w⟩
    have hpCone := (mem_carrier_iff α u v w).1 hp
    exact (mem_nonnegativeQuadrant_iff u v).2 ⟨hpCone.1, hpCone.2.1⟩
  have hpreimage :
      ((x, τ), z) ∈ interior ((Prod.fst : ((ℝ × ℝ) × ℝ) → ℝ × ℝ) ⁻¹' nonnegativeQuadrant) :=
    interior_mono hsubset hmem
  have hQ1 : (x, τ) ∈ interior nonnegativeQuadrant := by
    change
      ((x, τ), z) ∈
        (Prod.fst : ((ℝ × ℝ) × ℝ) → ℝ × ℝ) ⁻¹' interior nonnegativeQuadrant
    rw [←
      isOpenMap_fst.preimage_interior_eq_interior_preimage
        continuous_fst
        nonnegativeQuadrant] at hpreimage
    exact hpreimage
  have hcone : ((x, τ), z) ∈ carrier α := interior_subset hmem
  have hcone_mem := (mem_carrier_iff α x τ z).1 hcone
  have hx : 0 < x := (mem_interior_nonnegativeQuadrant_iff x τ).1 hQ1 |>.1
  have hτ : 0 < τ := (mem_interior_nonnegativeQuadrant_iff x τ).1 hQ1 |>.2
  have hz : |z| < geometricMean α (x, τ) := by
    by_contra hz_not
    have hz_eq : |z| = geometricMean α (x, τ) :=
      le_antisymm hcone_mem.2.2 (le_of_not_gt hz_not)
    let γ : ℝ → ((ℝ × ℝ) × ℝ) := fun s ↦ ((x, τ), s)
    have hpre :
        γ ⁻¹' interior (carrier α) ∈ nhds z := by
      exact (show Continuous γ by fun_prop).continuousAt.preimage_mem_nhds <|
        IsOpen.mem_nhds isOpen_interior (by simpa [γ] using hmem)
    rcases Metric.mem_nhds_iff.mp hpre with ⟨ε, hε, hεsub⟩
    by_cases hz_nonneg : 0 ≤ z
    · have hup : z + ε / 2 ∈ Metric.ball z ε := by
        have hhalf_nonneg : 0 ≤ z + ε / 2 - z := by linarith
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg hhalf_nonneg]
        linarith
      have hbad : γ (z + ε / 2) ∈ carrier α := interior_subset (hεsub hup)
      have hbad_mem := ((mem_carrier_iff α x τ (z + ε / 2)).1 hbad).2.2
      have habs_shift : |z + ε / 2| = |z| + ε / 2 := by
        rw [abs_of_nonneg (by linarith), abs_of_nonneg hz_nonneg]
      rw [habs_shift, hz_eq] at hbad_mem
      linarith
    · have hz_neg : z < 0 := lt_of_not_ge hz_nonneg
      have hdown : z - ε / 2 ∈ Metric.ball z ε := by
        have hdist : |(z - ε / 2 : ℝ) - z| = ε / 2 := by
          have hneg : z - ε / 2 - z = -(ε / 2) := by ring_nf
          have hhalf_neg : -(ε / 2 : ℝ) < 0 := by
            have hhalf_pos : 0 < (ε / 2 : ℝ) := by positivity
            linarith
          rw [hneg, abs_of_neg hhalf_neg]
          ring_nf
        rw [Metric.mem_ball, Real.dist_eq, hdist]
        linarith
      have hbad : γ (z - ε / 2) ∈ carrier α := interior_subset (hεsub hdown)
      have hbad_mem := ((mem_carrier_iff α x τ (z - ε / 2)).1 hbad).2.2
      have habs_shift : |z - ε / 2| = |z| + ε / 2 := by
        rw [abs_of_neg (by linarith), abs_of_neg hz_neg]
        ring_nf
      rw [habs_shift, hz_eq] at hbad_mem
      linarith
  -- Extract the coordinate positivity first, then rule out the boundary case in the `z` direction.
  exact ⟨hx, hτ, hz⟩

/-- For positive bases, the strict weighted geometric-mean bound on `|z|` is equivalent
to positivity of the difference between the squared weighted mean and `z²`. -/
theorem strictSlack_iff_sqSlackPos
    {α x τ z : ℝ} (hx : 0 < x) (hτ : 0 < τ) :
    |z| < geometricMean α (x, τ) ↔
      0 < Real.rpow x (2 * α) * Real.rpow τ (2 * (1 - α)) - z ^ (2 : ℕ) := by
  have hgeom_pos : 0 < geometricMean α (x, τ) := by
    -- Positivity of both bases makes the weighted geometric mean strictly positive.
    rw [geometricMean_apply]
    exact mul_pos (Real.rpow_pos_of_pos hx α) (Real.rpow_pos_of_pos hτ (1 - α))
  have hx_sq :
      (Real.rpow x α) ^ (2 : ℕ) = Real.rpow x (2 * α) := by
    calc
      (Real.rpow x α) ^ (2 : ℕ) = Real.rpow x (α * 2) := by
        symm
        simpa using (Real.rpow_mul_natCast (le_of_lt hx) α 2)
      _ = Real.rpow x (2 * α) := by ring_nf
  have hτ_sq :
      (Real.rpow τ (1 - α)) ^ (2 : ℕ) = Real.rpow τ (2 * (1 - α)) := by
    calc
      (Real.rpow τ (1 - α)) ^ (2 : ℕ) = Real.rpow τ ((1 - α) * 2) := by
        symm
        simpa using (Real.rpow_mul_natCast (le_of_lt hτ) (1 - α) 2)
      _ = Real.rpow τ (2 * (1 - α)) := by ring_nf
  have hgeom_sq :
      (geometricMean α (x, τ)) ^ (2 : ℕ) =
        Real.rpow x (2 * α) * Real.rpow τ (2 * (1 - α)) := by
    -- Normalize the square of the weighted geometric mean into the textbook `rpow` product.
    rw [geometricMean_apply, mul_pow, hx_sq, hτ_sq]
  rw [← hgeom_sq, sub_pos, sq_lt_sq, abs_of_pos hgeom_pos]

/-- At `((x₁, x₂), z)`, the scalar barrier is the negative logarithm of the squared
slack minus the two base logarithms. -/
theorem logBarrier_apply
    (α x₁ x₂ z : ℝ) :
    logBarrier α ((x₁, x₂), z) =
      -Real.log
          (Real.rpow x₁ (2 * α) * Real.rpow x₂ (2 * (1 - α)) - z ^ (2 : ℕ)) -
        Real.log x₁ - Real.log x₂ := by
  rfl

/-- Positive bases and strict weighted geometric-mean slack place a triple in the
interior of the scalar power cone. -/
private theorem mem_interior_of_strict
    {α x τ z : ℝ} (hx : 0 < x) (hτ : 0 < τ)
    (hz : |z| < geometricMean α (x, τ)) :
    ((x, τ), z) ∈ interior (carrier α) := by
  let p0 : ((ℝ × ℝ) × ℝ) := ((x, τ), z)
  let slack : ((ℝ × ℝ) × ℝ) → ℝ :=
    fun p ↦ geometricMean α p.1 - |p.2|
  have hx_mem : {p : ((ℝ × ℝ) × ℝ) | 0 < p.1.1} ∈ nhds p0 := by
    exact continuous_fst.fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hx)
  have hτ_mem : {p : ((ℝ × ℝ) × ℝ) | 0 < p.1.2} ∈ nhds p0 := by
    exact continuous_fst.snd.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hτ)
  have hslack_cont : ContinuousAt slack p0 := by
    have hx_cont :
        ContinuousAt (fun p : ((ℝ × ℝ) × ℝ) ↦ Real.rpow p.1.1 α) p0 :=
      (continuous_fst.fst.continuousAt).rpow_const (Or.inl hx.ne')
    have hτ_cont :
        ContinuousAt (fun p : ((ℝ × ℝ) × ℝ) ↦ Real.rpow p.1.2 (1 - α)) p0 :=
      (continuous_fst.snd.continuousAt).rpow_const (Or.inl hτ.ne')
    have habs_cont : ContinuousAt (fun p : ((ℝ × ℝ) × ℝ) ↦ |p.2|) p0 :=
      continuous_snd.continuousAt.abs
    simpa only [slack, geometricMean, Pi.sub_def, Pi.mul_def] using
      (hx_cont.mul hτ_cont).sub habs_cont
  have hslack_mem : {p : ((ℝ × ℝ) × ℝ) | 0 < slack p} ∈ nhds p0 := by
    have hslack0 : 0 < slack p0 := by
      simpa [p0, slack] using sub_pos.mpr hz
    exact hslack_cont.preimage_mem_nhds (Ioi_mem_nhds hslack0)
  have hmem :
      {p : ((ℝ × ℝ) × ℝ) | 0 < p.1.1} ∩
        ({p : ((ℝ × ℝ) × ℝ) | 0 < p.1.2} ∩
          {p : ((ℝ × ℝ) × ℝ) | 0 < slack p}) ∈ nhds p0 := by
    exact Filter.inter_mem hx_mem (Filter.inter_mem hτ_mem hslack_mem)
  refine mem_interior_iff_mem_nhds.mpr ?_
  refine Filter.mem_of_superset hmem ?_
  intro p hp
  rcases hp with ⟨hx', hp⟩
  rcases hp with ⟨hτ', hslack'⟩
  have hslack'' : 0 < slack p := hslack'
  -- The neighborhood already enforces the positive coordinates and strict slack inequality.
  refine (mem_carrier_iff α p.1.1 p.1.2 p.2).2 ?_
  refine ⟨le_of_lt hx', le_of_lt hτ', ?_⟩
  simpa [slack, sub_nonneg] using hslack''.le

/-- A triple belongs to the interior of the scalar power cone exactly when both bases
are positive and the absolute value of the third coordinate is strictly below their
weighted geometric mean. -/
theorem mem_interior_iff (α x₁ x₂ z : ℝ) :
    ((x₁, x₂), z) ∈ interior (carrier α) ↔
      0 < x₁ ∧ 0 < x₂ ∧ |z| < geometricMean α (x₁, x₂) :=
  ⟨strict_of_mem_interior, fun ⟨hx₁, hx₂, hz⟩ ↦ mem_interior_of_strict hx₁ hx₂ hz⟩

end PowerCone
