/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/LinearAlgebra/Matrix/Module.lean
-/

module

public import Mathlib.LinearAlgebra.Matrix.Module

/-!
## Some lemmas about `ι → M` as a module over the matrix ring
-/

@[expose] public section

variable {ι R M N : Type*} [Ring R] [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

open Matrix.Module

lemma LinearMap.add_mapMatrixModule (f g : M →ₗ[R] N) :
    (f + g).mapMatrixModule _ = f.mapMatrixModule ι + g.mapMatrixModule _ := by
  ext; simp

lemma LinearMap.smul_mapMatrixModule {R₀ : Type*} [CommRing R₀] [Algebra R₀ R] [Module R₀ N]
    (r : R₀) (f : M →ₗ[R] N) [IsScalarTower R₀ R N] :
    (r • f).mapMatrixModule ι = r • (f.mapMatrixModule ι) := by
  ext; simp
