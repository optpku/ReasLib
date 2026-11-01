import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.NormedSpace
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_1

import ReasLib.Analysis.Normed.Lp.PiLp
import ReasLib.Optimization.Algorithms.ProximalGradient.Dual

open scoped ENNReal BigOperators

noncomputable section

universe u

/- dual_block_duplication
The diagonal duplication operator sending `z` to the constant `p`-block vector
`(z, …, z)` in the `L²` block product `PiLp (2 : ENNReal) (fun _ : Fin p ↦ E)`. -/
#check (_root_.dual_block_duplication :
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℕ),
    E →L[ℝ] PiLp (2 : ENNReal) (fun _ : Fin p ↦ E))

/- dual_block_duplication_apply
Every block coordinate of the duplicated vector `𝒜(z)` is equal to `z`. -/
#check (_root_.dual_block_duplication_apply :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) (z : E) (i : Fin p),
    dual_block_duplication E p z i = z)

/- dual_block_duplication_norm_sq_apply
The duplicated `L²` block vector has squared norm `p * ‖z‖²`. -/
#check (_root_.dual_block_duplication_norm_sq_apply :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) (z : E),
    ‖dual_block_duplication E p z‖ ^ (2 : ℕ) = (p : ℝ) * ‖z‖ ^ (2 : ℕ))

/- dual_block_duplication_norm_apply
The duplication map scales every norm by `√p`. -/
#check (_root_.dual_block_duplication_norm_apply :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) (z : E),
    ‖dual_block_duplication E p z‖ = Real.sqrt (p : ℝ) * ‖z‖)

/- dual_block_duplication_opNorm_sq
The diagonal duplication operator on the `p`-fold `L²` block product has squared operator norm
`p`. -/
#check (_root_.dual_block_duplication_opNorm_sq :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (p : ℕ),
    ‖dual_block_duplication E p‖ ^ (2 : ℕ) = (p : ℝ))

/- dual_block_duplication_fdpg_lipschitz_constant_eq
Proposition 12.8. For the diagonal duplication operator `𝒜(z) = (z, …, z)`, the FDPG parameter
from Algorithm 12.1 satisfies `L = ‖𝒜‖² / σ = p / σ`. -/
#check (_root_.dual_block_duplication_fdpg_lipschitz_constant_eq :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (σ : PosReal) (p : ℕ),
    dual_based_proximal_gradient_dual_lipschitz_constant
        (dual_block_duplication E p) σ =
      (p : ℝ) / (σ : ℝ))
