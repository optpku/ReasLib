/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Lipschitz continuity of the Fréchet derivative on a set

A Lipschitz bound for the within derivative gives first-order continuous differentiability on a
uniquely differentiable set. On an open set the within and ambient derivatives agree at every
point of the set.
-/

@[expose] public section

universe u v

/-- A map `f` between real normed spaces has an `L`-Lipschitz derivative on `s` if it is
differentiable within the uniquely differentiable set `s` and its canonical within-derivative
map `fderivWithin ℝ f s` is `L`-Lipschitz on `s`. -/
def HasLipschitzDerivativeOnWith (L : NNReal) {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Set E) (f : E → F) : Prop :=
  DifferentiableOn ℝ f s ∧ UniqueDiffOn ℝ s ∧ LipschitzOnWith L (fderivWithin ℝ f s) s

namespace HasLipschitzDerivativeOnWith

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {L : NNReal} {s : Set E} {f : E → F}

/-- The on-set Lipschitz derivative condition is equivalent to within differentiability,
unique differentiability of the set, and the Lipschitz bound on the within derivative. -/
theorem iff : HasLipschitzDerivativeOnWith L s f ↔
    DifferentiableOn ℝ f s ∧ UniqueDiffOn ℝ s ∧ LipschitzOnWith L (fderivWithin ℝ f s) s :=
  Iff.rfl

/-- A differentiable map on a uniquely differentiable set has an `L`-Lipschitz derivative there
when its canonical within derivative satisfies the Lipschitz bound. -/
theorem mk (hd : DifferentiableOn ℝ f s) (hs : UniqueDiffOn ℝ s)
    (hl : LipschitzOnWith L (fderivWithin ℝ f s) s) :
    HasLipschitzDerivativeOnWith L s f :=
  ⟨hd, hs, hl⟩

/-- A map with an on-set Lipschitz derivative is differentiable within the set. -/
theorem differentiableOn (hf : HasLipschitzDerivativeOnWith L s f) :
    DifferentiableOn ℝ f s :=
  (iff.mp hf).1

/-- The on-set Lipschitz derivative condition requires unique differentiability of the set,
so the within derivative is intrinsic there. -/
theorem uniqueDiffOn (hf : HasLipschitzDerivativeOnWith L s f) : UniqueDiffOn ℝ s :=
  (iff.mp hf).2.1

/-- The canonical within derivative satisfies the specified Lipschitz bound on the set. -/
theorem lipschitz (hf : HasLipschitzDerivativeOnWith L s f) :
    LipschitzOnWith L (fderivWithin ℝ f s) s :=
  (iff.mp hf).2.2

/-- The Lipschitz within-derivative map is continuous on the set. -/
theorem continuousOn_fderivWithin (hf : HasLipschitzDerivativeOnWith L s f) :
    ContinuousOn (fderivWithin ℝ f s) s :=
  hf.lipschitz.continuousOn

/-- A map with a Lipschitz within derivative on a uniquely differentiable set is `C¹` on
that set. -/
theorem contDiffOn (hf : HasLipschitzDerivativeOnWith L s f) : ContDiffOn ℝ 1 f s := by
  simpa using
    (contDiffOn_succ_iff_fderivWithin (n := 0) hf.uniqueDiffOn).2
      ⟨hf.differentiableOn, by simp, contDiffOn_zero.mpr hf.continuousOn_fderivWithin⟩

/-- On an open set, the ambient derivative satisfies the same Lipschitz bound as the within
derivative. -/
theorem lipschitz_fderiv_of_isOpen
    (hf : HasLipschitzDerivativeOnWith L s f) (hs : IsOpen s) :
    LipschitzOnWith L (fderiv ℝ f) s := by
  intro x hx y hy
  simpa [fderivWithin_of_isOpen hs hx, fderivWithin_of_isOpen hs hy] using hf.lipschitz hx hy

/-- On an open set, Lipschitz control of the within derivative gives continuity of the
ambient derivative there. -/
theorem continuousOn_fderiv_of_isOpen
    (hf : HasLipschitzDerivativeOnWith L s f) (hs : IsOpen s) :
    ContinuousOn (fderiv ℝ f) s :=
  (hf.lipschitz_fderiv_of_isOpen hs).continuousOn

/-- The Lipschitz derivative condition on the whole space implies global `C¹` regularity. -/
theorem contDiff (hf : HasLipschitzDerivativeOnWith L Set.univ f) : ContDiff ℝ 1 f :=
  contDiffOn_univ.mp hf.contDiffOn

/-- The Lipschitz derivative condition on the whole space implies differentiability
everywhere. -/
theorem differentiable (hf : HasLipschitzDerivativeOnWith L Set.univ f) :
    Differentiable ℝ f :=
  differentiableOn_univ.mp hf.differentiableOn

/-- A constant map has an `L`-Lipschitz derivative on any uniquely differentiable set,
for every nonnegative Lipschitz constant `L`. -/
theorem const (L : NNReal) (s : Set E) (hs : UniqueDiffOn ℝ s) (c : F) :
    HasLipschitzDerivativeOnWith L s (fun _ : E ↦ c) := by
  refine mk (differentiableOn_const c) hs ?_
  rw [fderivWithin_fun_const]
  exact (LipschitzWith.const' (0 : E →L[ℝ] F)).lipschitzOnWith

end HasLipschitzDerivativeOnWith
