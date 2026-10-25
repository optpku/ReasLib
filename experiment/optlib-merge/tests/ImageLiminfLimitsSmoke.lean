import ReasLib
import experiment.«optlib-merge».tests.ImageLiminfLimitsRecovery
noncomputable section
open Set Filter Topology OptlibRecovery.ImageLiminf

-- Composition data retains the entire original sequence, not only an eventual replacement.
example {E : Type*} [NormedAddCommGroup E] (f : E → ℝ) (hf : LowerSemicontinuous f)
    (z : E) (x : ℕ → E) (hx : Tendsto x atTop (𝓝 z)) (hu : BddAbove (range (f ∘ x))) :
    (comp_real_liminf f hf z x hx hu).x = f ∘ x := rfl

-- A downward jump is lower semicontinuous; its limit value can be strictly below liminf.
example (x : ℕ → ℝ) (hx : Tendsto x atTop (𝓝 0))
    (hf : LowerSemicontinuous (fun t : ℝ => if t = 0 then 0 else 1)) :
    0 ≤ lim_inf (comp_real_liminf (fun t : ℝ => if t = 0 then 0 else 1) hf 0 x hx
      (by refine ⟨1, ?_⟩; rintro _ ⟨n, rfl⟩; dsimp; split_ifs <;> norm_num)) := by
  simpa only [if_pos rfl] using le_liminf_of_lowerSemicontinuous
    (fun t : ℝ => if t = 0 then 0 else 1) hf 0 x hx
    (by refine ⟨1, ?_⟩; rintro _ ⟨n, rfl⟩; dsimp; split_ifs <;> norm_num)

-- Four preserved source data constructors compose correctly, even for a negative constant.
example : lim_inf (const_real_liminf (-3)) = -3 := liminf_const_eq (-3)

-- Ordinary convergence is transported to the canonical liminf without constructing a source subsequence.
example (u : ℕ → ℝ) (z : ℝ) (hu : Tendsto u atTop (𝓝 z)) :
    Filter.liminf (tendsto_real_liminf z u hu).x atTop = z := by
  rw [←lim_inf_eq_filter_liminf]
  exact liminf_eq z u hu
