/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Seminorm.BilinearForm
public import Mathlib.Analysis.Normed.Group.Defs

/-!
# The normed space induced by a bilinear form

`LinearMap.BilinForm.PrimalSpace B` gives a real module a carrier indexed
by a bilinear form `B). When the associated quadratic map is positive
definite, the carrier inherits a real normed-space structure with norm
`x ↦ √(B x x)`.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*,
  Chapter 4.
-/

public section

noncomputable section

universe u

open LinearMap (BilinForm)

namespace LinearMap.BilinForm

variable {E : Type u} [instAdd : AddCommGroup E] [instModule : Module ℝ E]

/-- The carrier of a real module `E`, indexed by a bilinear form `B` to select its primal norm
when the quadratic map of `B` is positive definite. -/
@[expose] def PrimalSpace (_B : BilinForm ℝ E) := E

/-- The carrier indexed by `B` inherits the additive commutative group of `E`. -/
instance instAddCommGroupPrimalSpace (B : BilinForm ℝ E) :
    AddCommGroup (PrimalSpace B) :=
  instAdd

/-- The carrier indexed by `B` inherits the real module structure of `E`. -/
instance instModuleRealPrimalSpace (B : BilinForm ℝ E) :
    Module ℝ (PrimalSpace B) :=
  instModule

/-- For a bilinear form with positive-definite quadratic map, the primal seminorm defines the
additive norm `x ↦ √(B x x)` on `PrimalSpace B`. -/
@[expose] def primalAddGroupNorm
    (B : BilinForm ℝ E) [Fact B.toQuadraticMap.PosDef] : AddGroupNorm (PrimalSpace B) :=
  let p : Seminorm ℝ E := B.primalSeminorm Fact.out
  { toFun := p
    map_zero' := map_zero p
    add_le' := map_add_le_add p
    neg' := map_neg_eq_map p
    eq_zero_of_map_eq_zero' := fun _ hx ↦
      (B.primalSeminorm_isNorm Fact.out).eq_zero_of_map_eq_zero hx }

/-- The normed additive group on `PrimalSpace B` has the primal norm of the positive-definite
quadratic map of `B`. -/
instance instNormedAddCommGroupPrimalSpaceOfFactPosDefRealToQuadraticMap
    (B : BilinForm ℝ E) [Fact B.toQuadraticMap.PosDef] : NormedAddCommGroup (PrimalSpace B) :=
  AddGroupNorm.toNormedAddCommGroup (primalAddGroupNorm B)

/-- The inherited real scalar multiplication on `PrimalSpace B` is compatible with its primal
norm by homogeneity of the primal seminorm. -/
instance instNormedSpaceRealPrimalSpace
    (B : BilinForm ℝ E) [Fact B.toQuadraticMap.PosDef] : NormedSpace ℝ (PrimalSpace B) where
  toModule := instModuleRealPrimalSpace B
  norm_smul_le a x := by
    let p : Seminorm ℝ E := B.primalSeminorm Fact.out
    change p (a • x) ≤ ‖a‖ * p x
    exact le_of_eq (p.smul' a x)

/-- If the quadratic map of `B` is positive definite, the norm on `PrimalSpace B` equals the
primal seminorm of `B`. -/
@[simp] theorem primalSpace_norm_eq_bInducedNorm
    (B : BilinForm ℝ E) [Fact B.toQuadraticMap.PosDef] (x : PrimalSpace B) :
    ‖x‖ = B.primalSeminorm Fact.out x :=
  rfl

end LinearMap.BilinForm
