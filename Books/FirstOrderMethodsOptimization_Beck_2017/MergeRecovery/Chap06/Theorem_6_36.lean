import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_7
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_2
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_13
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_15
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_36
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap06.Theorem_6_30
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Data.EReal.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Order.Filter.Extr
import ReasLib.MergeRecovery.PrivateAccess

universe u

noncomputable section

section

variable {E : Type u}

private abbrev source0_epigraph_penalty (g : E → ℝ) : E × ℝ → EReal :=
  fun p ↦ ((g p.1 - p.2 : ℝ) : EReal)

/- Theorem 6.36 is `bridge/view`: the source-facing object is the projection mapping onto the
epigraph `epi(g)`. The canonical owners already exist upstream as Chapter 6's `prox[...]` and
`P[...]`, together with Chapter 2's `realEpigraph` and Theorem 6.30's owner residual
`level_set_projection_residual`. The only genuinely new source-facing datum in this file is
therefore the epigraph-specialized surface for that existing residual owner, obtained by viewing
`realEpigraph g` as the zero sublevel set of `(y, t) ↦ g y - t`. -/

/- The real epigraph of `g` is the zero sublevel set of the product-space penalty
`(y, t) ↦ g y - t`. -/
section

variable [NormedAddCommGroup E]

/- The residual function controlling projection onto the epigraph of `g` at `(x, s)`. When the
scaled proximal minimizer set of `g` at `x` is a singleton, this is exactly the textbook function
`ψ(λ) = g (prox_{λ g} (x)) - λ - s`. -/
section

variable {ι : Type u} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι
local notation "EP" => EuclideanSpace ℝ (Option ι)

/- The Euclidean product point `(x, s)` in `EuclideanSpace ℝ (Option ι)`, with horizontal
coordinates `x` and vertical coordinate `s`. -/
private abbrev source0_euclideanProductBase (p : EP) : E :=
  WithLp.toLp (p := (2 : ENNReal)) fun i ↦ p.ofLp (some i)

private abbrev source0_euclideanProductHeight (p : EP) : ℝ :=
  p.ofLp none

/- Helper for Theorem 6.36: the Euclidean epigraph penalty on `EP` is the finite-valued function
`p ↦ g (base p) - height p`. -/
private abbrev source0_euclidean_epigraph_penalty (g : E → ℝ) : EP → EReal :=
  fun p ↦ ((g (source0_euclideanProductBase p) - source0_euclideanProductHeight p : ℝ) : EReal)

/- Helper for Theorem 6.36: the repaired Euclidean residual uses the Euclidean ambient point
`euclideanProductPoint x s`, not the legacy max-norm product owner. -/
private abbrev source0_euclidean_epigraph_projection_residual
    (g : E → ℝ) (x : E) (s : ℝ) : ℝ → EReal :=
  level_set_projection_residual (source0_euclidean_epigraph_penalty g) 0 (euclideanProductPoint x s)

/- Helper for Theorem 6.36: the base coordinate of `euclideanProductPoint x s` is `x`. -/
private noncomputable abbrev source0_euclideanProductBaseLinear : EP →L[ℝ] E :=
  { toLinearMap :=
      { toFun := source0_euclideanProductBase
        map_add' := euclideanProductBase_add
        map_smul' := euclideanProductBase_smul }
    cont := by
      -- The coordinate projection is continuous in the Euclidean model.
      change Continuous
        (fun p : EP ↦ WithLp.toLp (p := (2 : ENNReal)) fun i ↦ p.ofLp (some i))
      fun_prop }

/- Helper for Theorem 6.36: the Euclidean base projection viewed as a continuous affine map. -/
private noncomputable abbrev source0_euclideanProductBaseAffine : EP →ᴬ[ℝ] E :=
  source0_euclideanProductBaseLinear.toContinuousAffineMap

/- Helper for Theorem 6.36: the adjoint of the Euclidean base projection. -/
private noncomputable abbrev source0_euclideanProductBaseAdjoint : E →L[ℝ] EP :=
  ContinuousLinearMap.adjoint source0_euclideanProductBaseLinear

/- Helper for Theorem 6.36: the bundled base projection evaluates to the coordinate projection. -/
end

section

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/- Helper for Theorem 6.36: a convex real-valued function becomes a proper closed convex
extended-real objective after coercion to `EReal`. -/
end

end
