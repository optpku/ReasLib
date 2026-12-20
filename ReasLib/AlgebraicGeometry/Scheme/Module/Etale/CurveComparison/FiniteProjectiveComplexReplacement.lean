/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FiniteFreeModuleResolution

/-!
# Initial stage of a projective chain complex replacement

A stage for replacing a chain complex `K` of modules records a projective
module, its outgoing differential, and its comparison map to the corresponding
term of `K`. In degree zero the projective module is free on the elements of
`K.X 0`. Its comparison map evaluates each basis vector at the element indexing
it, and its differential has zero target.
-/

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
