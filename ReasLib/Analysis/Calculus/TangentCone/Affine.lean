/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Positive tangent cones of affine level sets

At a point of the level set `{x | L x = b}` of a continuous real linear
map, the positive tangent cone equals the kernel of `L`. Feasible
displacements lie in the kernel, and continuity keeps their scaled limits
in it. Conversely, each kernel vector gives a feasible ray from the
base point.
-/

open scoped Topology

variable {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- At a feasible point `xBar` of the affine level set `{x | L x = b}` of a continuous real
linear map, the positive tangent cone is the kernel of `L`. Every kernel vector gives a
feasible ray through `xBar`. -/
public theorem posTangentConeAt_linearLevelSet
    (L : E →ₗ[ℝ] F) (hL : Continuous L) (b : F) {xBar : E} (hxBar : L xBar = b) :
    posTangentConeAt {x | L x = b} xBar = (L.ker : Set E) := by
  ext y
  constructor
  · intro hy
    rcases exists_fun_of_mem_tangentConeAt hy with ⟨α, l, hl, c, d, _, hlevel, hcd⟩
    change L y = 0
    have hzero : ∀ᶠ n in l, L (c n • d n) = 0 := by
      filter_upwards [hlevel] with n hn
      change L (xBar + d n) = b at hn
      have hd : L (d n) = 0 := by
        simpa [map_add, hxBar] using hn
      rw [NNReal.smul_def, map_smul, hd, smul_zero]
    have hLy : Filter.Tendsto (fun n ↦ L (c n • d n)) l (𝓝 (L y)) :=
      (hL.tendsto y).comp hcd
    have hzeroT : Filter.Tendsto (fun n ↦ L (c n • d n)) l (𝓝 (0 : F)) :=
      tendsto_const_nhds.congr' (hzero.mono fun _ hn ↦ hn.symm)
    exact tendsto_nhds_unique' hl hLy hzeroT
  · intro hy
    change L y = 0 at hy
    apply mem_posTangentConeAt_of_frequently_mem
    refine (Filter.Eventually.of_forall fun t ↦ ?_).frequently
    change L (xBar + t • y) = b
    simp [hxBar, hy]
