/-
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yuhao Jiang, Zaiwen Wen
-/

public import ReasLib.Analysis.Convex.Conjugate.Bilinear
public import Mathlib.Topology.Algebra.Module.Spaces.WeakBilin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Lower semicontinuity of Fenchel conjugates

A real bilinear pairing gives a lower semicontinuous Fenchel conjugate whenever
each section in the target variable is continuous. This applies to the weak
topology induced by the pairing. For evaluation against the algebraic dual,
it also applies on the primal side in a finite-dimensional Hausdorff real
topological vector space.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 14.
-/

public section

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The Fenchel conjugate under a real bilinear pairing is lower semicontinuous if all
pairing sections in its target variable are continuous. -/
theorem lowerSemicontinuous_fenchelConjugateBilin [TopologicalSpace F]
    (p : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal)
    (hp : ∀ x : E, Continuous fun y : F => p x y) :
    LowerSemicontinuous (fenchelConjugateBilin p f) := by
  have hrepr : fenchelConjugateBilin p f =
      fun y => ⨆ x : E, (p x y : EReal) - f x := by
    funext y
    rw [fenchelConjugateBilin_apply, sSup_range]
  rw [hrepr]
  refine lowerSemicontinuous_iSup fun x => ?_
  have hcont : Continuous fun y : F => (p x y : EReal) :=
    continuous_coe_real_ereal.comp (hp x)
  have hpair : Continuous fun y : F => ((p x y : EReal), -(f x)) :=
    hcont.prodMk continuous_const
  have hterm : LowerSemicontinuous (fun y : F => (p x y : EReal) + -(f x)) :=
    EReal.lowerSemicontinuous_add.comp hpair
  exact hterm

/-- The Fenchel conjugate under a real bilinear pairing is lower semicontinuous on
the target with the weak topology induced by the flipped pairing. -/
theorem lowerSemicontinuous_fenchelConjugateBilin_weak
    (p : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal) :
    LowerSemicontinuous (fun y : WeakBilin p.flip => fenchelConjugateBilin p f y) :=
  @lowerSemicontinuous_fenchelConjugateBilin E F _ _ _ _
    (WeakBilin.instTopologicalSpace (B := p.flip)) p f (WeakBilin.eval_continuous p.flip)

/-- Conjugation of a function on the algebraic dual under flipped evaluation is lower
semicontinuous on the primal finite-dimensional Hausdorff real topological vector space. -/
theorem lowerSemicontinuous_fenchelConjugateBilin_flip_eval
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [FiniteDimensional ℝ E] (g : Module.Dual ℝ E → EReal) :
    LowerSemicontinuous
      (fenchelConjugateBilin (LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ)).flip g) :=
  lowerSemicontinuous_fenchelConjugateBilin _ g fun φ =>
    LinearMap.continuous_of_finiteDimensional φ
