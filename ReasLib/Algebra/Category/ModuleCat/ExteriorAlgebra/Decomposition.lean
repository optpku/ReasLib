/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import ReasLib.Algebra.Category.ModuleCat.ExteriorAlgebra
public import ReasLib.Algebra.Category.ModuleCat.ExteriorPower.DegreeOne
public import ReasLib.Algebra.Category.ModuleCat.ExteriorPower.Total
import Mathlib.Tactic.CrossRefAttribute

/-!
# Decomposition of exterior algebras

The exterior algebra of a module is the coproduct of its homogeneous exterior powers. The
isomorphism in this file is explicit: it combines Mathlib's graded-algebra decomposition with
the identification of direct sums and categorical coproducts in `ModuleCat`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum

noncomputable section

universe u v

namespace ModuleCat

variable {R : Type u} [CommRing R]

namespace exteriorAlgebra

/-- The inclusion of the degree-`n` homogeneous exterior power into the exterior algebra. -/
@[stacks 01CF "homogeneous inclusion into an exterior algebra"]
noncomputable def powerι (M : ModuleCat.{v} R) (n : ℕ) :
    M.exteriorPower n ⟶ M.exteriorAlgebra :=
  ModuleCat.ofHom (⋀[R]^n M).subtype

/-- The graded-algebra decomposition with its concrete direct-sum target. -/
@[stacks 01CF "exterior algebra as a direct sum of exterior powers"]
noncomputable def directSumIso (M : ModuleCat.{v} R) :
    M.exteriorAlgebra ≅ ModuleCat.of R (⨁ n : ℕ, M.exteriorPower n) :=
  (DirectSum.decomposeAlgEquiv
    (fun n : ℕ ↦ ⋀[R]^n M)).toLinearEquiv.toModuleIso

/-- The exterior algebra is the categorical coproduct of its exterior powers. -/
@[stacks 01CF "exterior algebra as the coproduct of exterior powers"]
noncomputable def decompositionIso (M : ModuleCat.{v} R) :
    M.exteriorAlgebra ≅ ∐ fun n : ℕ ↦ M.exteriorPower n :=
  directSumIso M ≪≫
    (ModuleCat.coprodIsoDirectSum
      (fun n : ℕ ↦ M.exteriorPower n)).symm

end exteriorAlgebra

end ModuleCat
