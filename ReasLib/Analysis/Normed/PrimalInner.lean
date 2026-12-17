/-
Released under Apache 2.0 license as described in the file LICENSE.
Based on the primal space of ReasLib.Analysis.Normed.PrimalSpace.
-/

module

public import ReasLib.Analysis.Normed.PrimalSpace
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Ring

/-!
# Real inner product on the primal space of a bilinear form

The symmetric part of a positive definite form defines an inner product
inducing the existing norm.  The inner product is provided as a definition to be installed locally.
-/

public section

namespace LinearMap.BilinForm

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The symmetrized form on its induced normed space. -/
@[expose, implicit_reducible] noncomputable def primalInnerProductSpace (B : LinearMap.BilinForm ℝ E)
    [Fact B.toQuadraticMap.PosDef] :
    InnerProductSpace ℝ (PrimalSpace B) where
  toNormedSpace := instNormedSpaceRealPrimalSpace B
  inner x y := (B x y + B y x) / 2
  norm_sq_eq_re_inner x := by
    change ‖x‖ ^ 2 = (B x x + B x x) / 2
    rw [primalSpace_norm_eq_bInducedNorm, primalSeminorm_apply,
      Real.sq_sqrt (show 0 ≤ B x x from (Fact.out : B.toQuadraticMap.PosDef).nonneg x)]
    ring
  conj_inner_symm x y := by
    change (starRingEnd ℝ) ((B y x + B x y) / 2) = (B x y + B y x) / 2
    rw [starRingEnd_apply, star_trivial, add_comm]
  add_left := by
    suffices ∀ x y z : E, (B (x + y) z + B z (x + y)) / 2 =
        (B x z + B z x) / 2 + (B y z + B z y) / 2 from this
    intro x y z
    rw [map_add, LinearMap.add_apply, map_add]
    ring
  smul_left := by
    suffices ∀ (x y : E) (r : ℝ), (B (r • x) y + B y (r • x)) / 2 =
        (starRingEnd ℝ) r * ((B x y + B y x) / 2) from this
    intro x y r
    rw [map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul,
      starRingEnd_apply, star_trivial]
    ring

end LinearMap.BilinForm
