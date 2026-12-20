/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import ReasLib.Analysis.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Lipschitz bounds for Taylor coefficients

`taylorCoeffLipschitzClass` describes real-valued functions admitting a formal
Taylor series on a set with a Lipschitz bound on a specified coefficient.
On a uniquely differentiable set, this gives a bound on the corresponding
iterated Fréchet derivative. The bounds for linear combinations are weighted
by the absolute values of the scalar coefficients.

For global series the module records existence of a Lipschitz bound at order
`p - 1` and defines the infimum of all such bounds. It also shows that a real
scalar field that is continuously differentiable at a point is locally
Lipschitz there.
-/

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The set of real-valued functions on `E` with `p ≤ k` that admit a Taylor series through
order `k` on `Q` whose `p`-th coefficient is `L`-Lipschitz on `Q`. -/
@[expose] public def taylorCoeffLipschitzClass (k p : ℕ) (L : NNReal) (Q : Set E) :
    Set (E → ℝ) :=
  {g | p ≤ k ∧ ∃ P : E → FormalMultilinearSeries ℝ E ℝ,
    HasFTaylorSeriesUpToOn k g P Q ∧
      LipschitzOnWith L (fun x ↦ P x p) Q}

/-- Membership is equivalent to the order bound `p ≤ k` and the existence of a Taylor series
through order `k` on `Q` with `L`-Lipschitz `p`-th coefficient on `Q`. -/
@[simp] public theorem mem_taylorCoeffLipschitzClass_iff
    (k p : ℕ) (L : NNReal) (f : E → ℝ) (Q : Set E) :
    f ∈ taylorCoeffLipschitzClass k p L Q ↔
      p ≤ k ∧ ∃ P : E → FormalMultilinearSeries ℝ E ℝ,
        HasFTaylorSeriesUpToOn k f P Q ∧
          LipschitzOnWith L (fun x ↦ P x p) Q :=
  Iff.rfl

namespace taylorCoeffLipschitzClass

/-- Membership implies that the Lipschitz coefficient index `p` is at most the Taylor order `k`. -/
public theorem order_le {k p : ℕ} {L : NNReal} {f : E → ℝ} {Q : Set E}
    (hf : f ∈ taylorCoeffLipschitzClass k p L Q) :
    p ≤ k := by
  exact hf.1

/-- A member admits a Taylor series through order `k` on `Q` whose `p`-th coefficient is
`L`-Lipschitz on `Q`. -/
public theorem exists_taylorSeries
    {k p : ℕ} {L : NNReal} {f : E → ℝ} {Q : Set E}
    (hf : f ∈ taylorCoeffLipschitzClass k p L Q) :
    ∃ P : E → FormalMultilinearSeries ℝ E ℝ,
      HasFTaylorSeriesUpToOn k f P Q ∧
        LipschitzOnWith L (fun x ↦ P x p) Q := by
  exact hf.2

/-- A function with a Taylor series through order `p - 1` on `s` whose coefficient at that
order is `L`-Lipschitz is continuously differentiable through order `p - 1` on `s`. -/
public theorem contDiffOn
    {p : ℕ} {f : E → ℝ} {s : Set E} {L : NNReal}
    (hf : f ∈ taylorCoeffLipschitzClass (p - 1) (p - 1) L s) :
    ContDiffOn ℝ (p - 1 : ℕ) f s := by
  rcases exists_taylorSeries hf with ⟨P, hP, _⟩
  exact hP.contDiffOn

/-- On a uniquely differentiable set `s`, a Taylor series through order `p - 1` with an
`L`-Lipschitz coefficient at that order bounds the norm of the difference of the iterated
within derivatives at `x, y ∈ s` by `L * ‖x - y‖`. -/
public theorem norm_sub_le_iteratedFDerivWithin
    {p : ℕ} {f : E → ℝ} {s : Set E} {L : NNReal}
    (hf : f ∈ taylorCoeffLipschitzClass (p - 1) (p - 1) L s) (hs : UniqueDiffOn ℝ s)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖iteratedFDerivWithin ℝ (p - 1) f s x - iteratedFDerivWithin ℝ (p - 1) f s y‖ ≤
      (L : ℝ) * ‖x - y‖ := by
  rcases exists_taylorSeries hf with ⟨P, hP, hLip⟩
  simpa only [dist_eq_norm, hP.eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl hs hx,
    hP.eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl hs hy] using hLip.dist_le_mul x hx y hy

/-- The linear combination of two real-valued functions admitting Taylor series through order
`k` on `Q` with `L₁`- and `L₂`-Lipschitz `p`-th coefficients admits a Taylor series whose
`p`-th coefficient is `(‖α₁‖₊ * L₁ + ‖α₂‖₊ * L₂)`-Lipschitz on `Q`. -/
public theorem smul_add
    {k p : ℕ} {Q : Set E} {L₁ L₂ : NNReal} {f₁ f₂ : E → ℝ} {α₁ α₂ : ℝ}
    (hf₁ : f₁ ∈ taylorCoeffLipschitzClass k p L₁ Q)
    (hf₂ : f₂ ∈ taylorCoeffLipschitzClass k p L₂ Q) :
    α₁ • f₁ + α₂ • f₂ ∈ taylorCoeffLipschitzClass k p (‖α₁‖₊ * L₁ + ‖α₂‖₊ * L₂) Q := by
  rcases exists_taylorSeries hf₁ with ⟨P₁, hP₁, hLip₁⟩
  rcases exists_taylorSeries hf₂ with ⟨P₂, hP₂, hLip₂⟩
  refine ⟨order_le hf₁, ⟨α₁ • P₁ + α₂ • P₂, ?_, ?_⟩⟩
  -- Transport the Taylor witnesses through scalar multiplication and addition.
  · convert (hP₁.continuousLinearMap_comp (ContinuousLinearMap.lsmul ℝ ℝ α₁)).add
      (hP₂.continuousLinearMap_comp (ContinuousLinearMap.lsmul ℝ ℝ α₂)) using 1 <;>
      ext <;> rfl
  -- Combine the Lipschitz bounds on the `p`-th coefficient.
  · have hLip₁' : LipschitzOnWith (‖α₁‖₊ * L₁) (fun x ↦ α₁ • P₁ x p) Q := by
      simpa using! (lipschitzWith_smul α₁).comp_lipschitzOnWith hLip₁
    have hLip₂' : LipschitzOnWith (‖α₂‖₊ * L₂) (fun x ↦ α₂ • P₂ x p) Q := by
      simpa using! (lipschitzWith_smul α₂).comp_lipschitzOnWith hLip₂
    simpa [Pi.smul_apply, Pi.add_apply] using hLip₁'.add hLip₂'

end taylorCoeffLipschitzClass

public section

/-- A real-valued function has finite degree-`p` Lipschitz control if it admits a global Taylor
series through order `p - 1` whose coefficient at that order is Lipschitz. -/
class HasIteratedFDerivLipschitzConstantOfDegree (p : ℕ) (f : E → ℝ) : Prop where
  /-- Existence of a global degree-`p` Lipschitz constant for the `(p - 1)`st derivative of `f`.
  -/
  exists_mem : ∃ L : NNReal, f ∈ taylorCoeffLipschitzClass (p - 1) (p - 1) L Set.univ

namespace HasIteratedFDerivLipschitzConstantOfDegree

/-- A specified Lipschitz bound on the global Taylor coefficient at order `p - 1` gives finite
degree-`p` Lipschitz control. -/
theorem of_constant
    {L : NNReal} {p : ℕ} {f : E → ℝ}
    (hL : f ∈ taylorCoeffLipschitzClass (p - 1) (p - 1) L Set.univ) :
    HasIteratedFDerivLipschitzConstantOfDegree p f :=
  ⟨⟨L, hL⟩⟩

/-- The existence of a global Taylor-Lipschitz bound at order `p - 1` gives finite degree-`p`
Lipschitz control. -/
theorem of_exists
    {p : ℕ} {f : E → ℝ}
    (h : ∃ L : NNReal, f ∈ taylorCoeffLipschitzClass (p - 1) (p - 1) L Set.univ) :
    HasIteratedFDerivLipschitzConstantOfDegree p f :=
  ⟨h⟩

/-- Finite degree-`p` Lipschitz control of the `(p - 1)`st derivative implies
`C^(p - 1)` regularity. -/
theorem contDiff
    {p : ℕ} {f : E → ℝ}
    [hf : HasIteratedFDerivLipschitzConstantOfDegree p f] :
    ContDiff ℝ (p - 1 : ℕ) f := by
  rcases hf.exists_mem with ⟨L, hL⟩
  exact contDiffOn_univ.mp <| taylorCoeffLipschitzClass.contDiffOn (p := p) hL

/-- A global Taylor-Lipschitz bound `L` at order `p - 1` bounds the norm of the difference of
the corresponding iterated derivatives at `x` and `y` by `L * ‖x - y‖`. -/
theorem norm_sub_le
    {L : NNReal} {p : ℕ} {f : E → ℝ}
    (hL : f ∈ taylorCoeffLipschitzClass (p - 1) (p - 1) L Set.univ)
    (x y : E) :
    ‖iteratedFDeriv ℝ (p - 1) f x - iteratedFDeriv ℝ (p - 1) f y‖ ≤ (L : ℝ) * ‖x - y‖ := by
  simpa [iteratedFDerivWithin_univ] using
    taylorCoeffLipschitzClass.norm_sub_le_iteratedFDerivWithin (p := p) hL
      (uniqueDiffOn_univ : UniqueDiffOn ℝ (Set.univ : Set E))
      (x := x) (y := y) (Set.mem_univ x) (Set.mem_univ y)

end HasIteratedFDerivLipschitzConstantOfDegree

/-- The canonical degree-`p` Lipschitz constant `L_p(f)`, defined as the infimum of all global
Taylor-Lipschitz constants at order `p - 1` once `f` admits such a constant. -/
@[expose] noncomputable def iteratedFDerivLipschitzConstantOfDegree
    (f : E → ℝ) (p : ℕ) [HasIteratedFDerivLipschitzConstantOfDegree p f] : NNReal :=
  sInf {L : NNReal | f ∈ taylorCoeffLipschitzClass (p - 1) (p - 1) L Set.univ}

/-- For a function with finite degree-`p` Lipschitz control, the infimum of its global
Taylor-Lipschitz bounds at order `p - 1` is strictly positive as a real number. -/
class HasPositiveIteratedFDerivLipschitzConstantOfDegree
    (p : ℕ) (f : E → ℝ) [HasIteratedFDerivLipschitzConstantOfDegree p f] : Prop where
  /-- Positivity of the canonical infimum `L_p(f)`. -/
  pos : 0 < (iteratedFDerivLipschitzConstantOfDegree f p : ℝ)

/-- The optimal degree-`p` Lipschitz constant coerces to a strictly positive real number
under the finiteness and positivity certificates. -/
theorem HasPositiveIteratedFDerivLipschitzConstantOfDegree.lipschitzConstant_pos
    {p : ℕ} {f : E → ℝ}
    [HasIteratedFDerivLipschitzConstantOfDegree p f]
    [hf : HasPositiveIteratedFDerivLipschitzConstantOfDegree p f] :
    0 < (iteratedFDerivLipschitzConstantOfDegree f p : ℝ) :=
  hf.pos

/-- A real scalar field that is `C¹` at `x` is locally Lipschitz there, with a Lipschitz
bound on a positive-radius closed ball centered at `x`. -/
theorem ContDiffAt.locallyLipschitzAt {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 1 f x) :
    LocallyLipschitzAt f x :=
  locallyLipschitzAt_iff_exists_lipschitzOnWith_nhds.mpr hf.exists_lipschitzOnWith
