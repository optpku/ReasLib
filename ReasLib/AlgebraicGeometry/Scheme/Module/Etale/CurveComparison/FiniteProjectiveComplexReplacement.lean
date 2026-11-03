/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FiniteFreeModuleResolution

@[expose] public section
open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject
noncomputable section
universe u

namespace FiniteProjectiveComplexReplacement
variable (S : Type u) [Ring S]
variable (K : ChainComplex (ModuleCat.{u} S) ℕ)

/-- One explicit free-stage construction, retaining its actual map to K and
its outgoing differential. This is internal algorithmic data, not an assumed comparison package. -/
structure Stage (n : ℕ) where
  P : ModuleCat.{u} S
  previous : ModuleCat.{u} S
  d : P ⟶ previous
  ε : P ⟶ K.X n
  projective : Projective P

/-- Begin with the free module on the actual degree-zero vectors. -/
def initial : Stage S K 0 where
  P := FiniteFreeModuleResolution.free S (K.X 0)
  previous := 0
  d := 0
  ε := FiniteFreeModuleResolution.evaluation S (K.X 0)
  projective := by
    change Projective (ModuleCat.of S ((K.X 0) →₀ S))
    infer_instance

end FiniteProjectiveComplexReplacement
