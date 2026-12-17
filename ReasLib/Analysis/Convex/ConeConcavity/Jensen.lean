/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Convex.ConeConcavity
import ReasLib.Analysis.Convex.Hessian.SecondDerivative
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Jensen's inequality in a closed cone order -/

public section

namespace IsThreeTimesContDiffConcaveOnWith

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Q : Set X} {K : ConvexCone ℝ Y} {ξ : X → Y}

/-- At a point of the open domain the zero direction forces the cone to contain zero. -/
theorem zero_mem_of_interior (hξ : IsThreeTimesContDiffConcaveOnWith Q K ξ)
    {x : X} (hx : x ∈ interior Q) : (0 : Y) ∈ K := by
  have hz : iteratedFDeriv ℝ 2 ξ x (fun _ => 0) = 0 :=
    ContinuousMultilinearMap.map_coord_zero _ 0 rfl
  simpa only [hz, neg_zero] using hξ.neg_iteratedFDeriv_two_mem hx 0

/-- Separating the Jensen defect from the cone would give a continuous scalarization
with nonnegative second derivative and a violated convexity inequality. -/
theorem jensen (hξ : IsThreeTimesContDiffConcaveOnWith Q K ξ)
    {x y : X} (hx : x ∈ interior Q) (hy : y ∈ interior Q)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b = 1) :
    ξ (a • x + b • y) - (a • ξ x + b • ξ y) ∈ K := by
  by_contra h
  obtain ⟨f,c,hc,he⟩ := geometric_hahn_banach_closed_point K.convex hξ.toFact.out h
  have hc0 : 0 < c := by simpa using hc 0 (hξ.zero_mem_of_interior hx)
  have hneg (z : Y) (hz : z ∈ K) : f z ≤ 0 := by
    by_contra! hpos
    have ht := hc _ (K.smul_mem (div_pos hc0 hpos) hz)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at ht
    exact (lt_irrefl c) ht
  have hdiff : ContDiffOn ℝ 2 (f ∘ ξ) (interior Q) :=
    f.contDiff.comp_contDiffOn (hξ.contDiffOn.of_le (by norm_num))
  have hconv : ConvexOn ℝ (interior Q) (f ∘ ξ) := by
    refine (convexOn_iff_iteratedFDeriv_nonneg isOpen_interior
      hξ.convex_domain.interior hdiff).2 ?_
    intro z hz v
    have hv : ![v, v] = fun _ : Fin 2 => v := by
      funext i
      fin_cases i <;> rfl
    have h1 := hneg _ (hξ.neg_iteratedFDeriv_two_mem hz v)
    rw [map_neg, neg_nonpos] at h1
    rw [hv, f.iteratedFDeriv_comp_left
      (hξ.contDiffOn.contDiffAt (isOpen_interior.mem_nhds hz)) (by norm_num)]
    exact h1
  have hle := hconv.2 hx hy ha hb hs
  simp only [map_sub, map_add, map_smul, Function.comp_apply, smul_eq_mul] at he hle
  linarith

end IsThreeTimesContDiffConcaveOnWith
