/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Suwan Wu, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.HyperplaneSeparation
public import ReasLib.Analysis.Convex.HyperbolicRegion
import Mathlib.Topology.Algebra.Module.Equiv.Basic
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import Mathlib.Topology.Algebra.Module.Equiv.Prod
import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Disjoint closed convex sets without strong separation

In the real plane, the epigraph of the reciprocal on the positive ray
and the nonnegative horizontal ray are closed, convex, and disjoint.
Their sup-norm thickenings intersect at every positive radius `ε` at
`(ε⁻¹, ε)`. This rules out strong separation by a hyperplane.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 11.
-/

public section

open scoped Pointwise

namespace ReasLib.Analysis.Convex

/-- The closed convex reciprocal epigraph in two real coordinates, described by
`0 ≤ x 0` and `1 ≤ x 0 * x 1`. -/
@[expose] def reciprocalEpigraphFinTwo : Set (Fin 2 → Real) :=
  {x | 0 ≤ x 0 ∧ (1 : Real) ≤ x 0 * x 1}

/-- The closed convex ray on the horizontal axis in two real coordinates. -/
@[expose] def nonnegativeHorizontalRayFinTwo : Set (Fin 2 → Real) :=
  {x | 0 ≤ x 0 ∧ x 1 = 0}

/-- The first coordinate of every point in the reciprocal epigraph is positive. -/
private lemma fst_pos_of_mem_reciprocalEpigraphFinTwo {x : Fin 2 → Real} (hx : x ∈ reciprocalEpigraphFinTwo) : 0 < x 0 := by
  rcases hx with ⟨hx0, hxprod⟩
  have hx0ne : x 0 ≠ 0 := by
    intro h0
    have : (1 : Real) ≤ 0 := by simpa [h0] using hxprod
    linarith
  exact lt_of_le_of_ne hx0 (by simpa [eq_comm] using hx0ne)

/-- The reciprocal of the first coordinate is at most the second coordinate on the epigraph. -/
private lemma inv_fst_le_snd_of_mem_reciprocalEpigraphFinTwo {x : Fin 2 → Real} (hx : x ∈ reciprocalEpigraphFinTwo) :
    (x 0)⁻¹ ≤ x 1 := by
  have hx0pos : 0 < x 0 := fst_pos_of_mem_reciprocalEpigraphFinTwo hx
  exact (inv_le_iff_one_le_mul₀' hx0pos).2 hx.2

/-- The reciprocal epigraph and the nonnegative horizontal ray are closed, convex, and disjoint. -/
lemma reciprocalEpigraphFinTwo_ray_closed_convex_disjoint :
    IsClosed reciprocalEpigraphFinTwo ∧
      IsClosed nonnegativeHorizontalRayFinTwo ∧
        Convex Real reciprocalEpigraphFinTwo ∧
          Convex Real nonnegativeHorizontalRayFinTwo ∧ Disjoint reciprocalEpigraphFinTwo nonnegativeHorizontalRayFinTwo := by
  let e := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  have hEpigraph : reciprocalEpigraphFinTwo = e ⁻¹' reciprocalEpigraph := by
    ext x
    change x ∈ reciprocalEpigraphFinTwo ↔ (x 0, x 1) ∈ reciprocalEpigraph
    rw [mem_reciprocalEpigraph_iff]
    constructor
    · intro hx
      exact ⟨fst_pos_of_mem_reciprocalEpigraphFinTwo hx,
        by simpa only [one_div] using inv_fst_le_snd_of_mem_reciprocalEpigraphFinTwo hx⟩
    · rintro ⟨hx, hxy⟩
      exact ⟨hx.le, (inv_le_iff_one_le_mul₀' hx).mp (by simpa only [one_div] using hxy)⟩
  have hRay : nonnegativeHorizontalRayFinTwo = e ⁻¹' nonnegativeHorizontalRay := by
    ext x
    exact (mem_nonnegativeHorizontalRay_iff (x 0, x 1)).symm
  have hRayClosed : IsClosed nonnegativeHorizontalRay :=
    isClosed_Ici.prod isClosed_singleton
  have hRayConvex : Convex ℝ nonnegativeHorizontalRay :=
    (convex_Ici (0 : ℝ)).prod (convex_singleton (0 : ℝ))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hEpigraph]
    exact isClosed_reciprocalEpigraph.preimage e.continuous
  · rw [hRay]
    exact hRayClosed.preimage e.continuous
  · rw [hEpigraph]
    exact convex_reciprocalEpigraph.linear_preimage e.toLinearEquiv.toLinearMap
  · rw [hRay]
    exact hRayConvex.linear_preimage e.toLinearEquiv.toLinearMap
  · refine Set.disjoint_left.mpr ?_
    intro x hxEpigraph hxRay
    have hzero : x 1 = 0 := hxRay.2
    have hprod := hxEpigraph.2
    rw [hzero, mul_zero] at hprod
    exact (not_le_of_gt zero_lt_one) hprod

/-- The sup-norm thickenings of the reciprocal epigraph and the nonnegative horizontal ray
intersect at every positive radius `ε`, at the point `(ε⁻¹, ε)`. -/
lemma reciprocalEpigraphFinTwo_ray_thickenings_intersect :
    ∀ ε : Real,
      ε > 0 →
        let B : Set (Fin 2 → Real) := {x | ‖x‖ ≤ (1 : Real)}
        ∃ z, z ∈ reciprocalEpigraphFinTwo + (ε • B) ∧ z ∈ nonnegativeHorizontalRayFinTwo + (ε • B) := by
  intro ε hεpos
  classical
  dsimp
  set B : Set (Fin 2 → Real) := {x | ‖x‖ ≤ (1 : Real)} with hB
  -- explicit witness `z = (ε⁻¹, ε)`.
  let z : Fin 2 → Real := ![ε⁻¹, ε]
  let y : Fin 2 → Real := ![ε⁻¹, (0 : Real)]
  let u : Fin 2 → Real := Pi.single (1 : Fin 2) (1 : Real)
  have huB : u ∈ B := by
    have hunorm : ‖u‖ = (1 : Real) := by
      simpa [u] using
        (Pi.norm_single (ι := Fin 2) (G := fun _ : Fin 2 => Real) (i := (1 : Fin 2))
          (y := (1 : Real)))
    have hunorm_le : ‖u‖ ≤ (1 : Real) := by simp [hunorm]
    simpa [B] using hunorm_le
  have hzC1 : z ∈ reciprocalEpigraphFinTwo := by
    have hz0pos : 0 < (ε⁻¹ : Real) := inv_pos.2 hεpos
    refine ⟨le_of_lt hz0pos, ?_⟩
    -- `ε⁻¹ * ε = 1`
    have : (1 : Real) ≤ (ε⁻¹ : Real) * ε := by
      simp [inv_mul_cancel₀ (ne_of_gt hεpos)]
    simpa [z] using this
  have hyC2 : y ∈ nonnegativeHorizontalRayFinTwo := by
    have hy0pos : 0 < (ε⁻¹ : Real) := inv_pos.2 hεpos
    refine ⟨le_of_lt hy0pos, ?_⟩
    simp [y]
  have hz_mem_C1 : z ∈ reciprocalEpigraphFinTwo + (ε • B) := by
    have h0B : (0 : Fin 2 → Real) ∈ B := by simp [B]
    have h0 : (0 : Fin 2 → Real) ∈ ε • B := by
      refine ⟨0, h0B, by simp⟩
    refine ⟨z, hzC1, 0, h0, by simp⟩
  have hz_mem_C2 : z ∈ nonnegativeHorizontalRayFinTwo + (ε • B) := by
    have hεu : (ε • u : Fin 2 → Real) ∈ ε • B := by
      exact ⟨u, huB, rfl⟩
    refine ⟨y, hyC2, (ε • u), hεu, ?_⟩
    -- compute `y + ε•u = z`
    ext i
    fin_cases i <;> simp [z, y, u]
  exact ⟨z, hz_mem_C1, hz_mem_C2⟩

/-- No hyperplane strongly separates the reciprocal epigraph and the nonnegative horizontal ray. -/
lemma reciprocalEpigraphFinTwo_ray_not_strongly_separated :
    ¬ (∃ H, HyperplaneSeparatesStrongly 2 H reciprocalEpigraphFinTwo nonnegativeHorizontalRayFinTwo) := by
  intro h
  rcases h with ⟨H, hH⟩
  rcases hH with ⟨_, _, b, β, _, _, ε, hεpos, hcases⟩
  set B : Set (Fin 2 → Real) := {x | ‖x‖ ≤ (1 : Real)}
  have hcases' :
      ((reciprocalEpigraphFinTwo + (ε • B) ⊆ {x : Fin 2 → Real | x ⬝ᵥ b < β} ∧
            nonnegativeHorizontalRayFinTwo + (ε • B) ⊆ {x : Fin 2 → Real | β < x ⬝ᵥ b}) ∨
        (nonnegativeHorizontalRayFinTwo + (ε • B) ⊆ {x : Fin 2 → Real | x ⬝ᵥ b < β} ∧
            reciprocalEpigraphFinTwo + (ε • B) ⊆ {x : Fin 2 → Real | β < x ⬝ᵥ b})) := by
    simpa [B] using hcases
  have hinter :
      ∃ z, z ∈ reciprocalEpigraphFinTwo + (ε • B) ∧ z ∈ nonnegativeHorizontalRayFinTwo + (ε • B) := by
    simpa [B] using (reciprocalEpigraphFinTwo_ray_thickenings_intersect (ε := ε) hεpos)
  rcases hinter with ⟨z, hz1, hz2⟩
  cases hcases' with
  | inl hsub =>
      rcases hsub with ⟨hC1, hC2⟩
      have hzlt : z ⬝ᵥ b < β := hC1 hz1
      have hzgt : β < z ⬝ᵥ b := hC2 hz2
      exact (lt_irrefl β) (lt_trans hzgt hzlt)
  | inr hsub =>
      rcases hsub with ⟨hC2, hC1⟩
      have hzlt : z ⬝ᵥ b < β := hC2 hz2
      have hzgt : β < z ⬝ᵥ b := hC1 hz1
      exact (lt_irrefl β) (lt_trans hzgt hzlt)

end ReasLib.Analysis.Convex

open ReasLib.Analysis.Convex

/-- There exist disjoint closed convex sets in real coordinate space that admit no strongly
separating hyperplane. -/
theorem exists_disjoint_closed_convex_not_hyperplaneSeparatesStrongly :
    ∃ (n : Nat) (C₁ C₂ : Set (Fin n → Real)),
      IsClosed C₁ ∧
        IsClosed C₂ ∧
          Convex Real C₁ ∧
            Convex Real C₂ ∧
              Disjoint C₁ C₂ ∧ ¬ (∃ H, HyperplaneSeparatesStrongly n H C₁ C₂) := by
  refine ⟨2, reciprocalEpigraphFinTwo, nonnegativeHorizontalRayFinTwo, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact reciprocalEpigraphFinTwo_ray_closed_convex_disjoint.1
  · exact reciprocalEpigraphFinTwo_ray_closed_convex_disjoint.2.1
  · exact reciprocalEpigraphFinTwo_ray_closed_convex_disjoint.2.2.1
  · exact reciprocalEpigraphFinTwo_ray_closed_convex_disjoint.2.2.2.1
  · exact reciprocalEpigraphFinTwo_ray_closed_convex_disjoint.2.2.2.2
  · exact reciprocalEpigraphFinTwo_ray_not_strongly_separated
