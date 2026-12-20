/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.Determinant.Construction
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Scalar extension on exterior algebra generators

For a commutative `R`-algebra `S`, the scalar extension map on a module `M`
sends `m` to `1 ⊗ₜ[R] m`. Composing it with the degree-one inclusion into
the exterior algebra over `S` gives an `R`-linear map whose values square to zero.
The universal property of the exterior algebra extends it to an `R`-algebra
homomorphism from the exterior algebra of `M` to that of the scalar-extended module.
-/

@[expose] public section

open scoped TensorProduct Module.Determinant

noncomputable section

universe u

namespace DeterminantScalarChange

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
variable (M : Type u) [AddCommGroup M] [Module R M]

-- Local instance justification (defeq pin): the exterior lift uses the R-algebra structure composed through the specified S-algebra.
local instance : Algebra R (ExteriorAlgebra S (S ⊗[R] M)) :=
  Algebra.compHom (ExteriorAlgebra S (S ⊗[R] M)) (algebraMap R S)

-- Local instance justification (defeq pin): scalar restriction of the exterior generator uses the preceding composed algebra structure.
local instance : IsScalarTower R S (ExteriorAlgebra S (S ⊗[R] M)) := by
  apply IsScalarTower.of_algebraMap_eq'
  rfl

/-- The actual degree-one map m ↦ ι(1⊗m). -/
def generators : M →ₗ[R] ExteriorAlgebra S (S ⊗[R] M) :=
  { toFun := fun m => ExteriorAlgebra.ι S ((1 : S) ⊗ₜ[R] m)
    map_add' := by
      intro m n
      rw [TensorProduct.tmul_add, map_add]
    map_smul' := by
      intro r m
      change ExteriorAlgebra.ι S ((1 : S) ⊗ₜ[R] (r • m)) =
        r • ExteriorAlgebra.ι S ((1 : S) ⊗ₜ[R] m)
      calc
        ExteriorAlgebra.ι S ((1 : S) ⊗ₜ[R] (r • m)) =
            ExteriorAlgebra.ι S ((r • (1 : S)) • ((1 : S) ⊗ₜ[R] m)) := by
          simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        _ = (r • (1 : S)) • ExteriorAlgebra.ι S ((1 : S) ⊗ₜ[R] m) :=
          map_smul (ExteriorAlgebra.ι S) _ _
        _ = r • ExteriorAlgebra.ι S ((1 : S) ⊗ₜ[R] m) :=
          smul_one_smul S r _ }

/-- The exterior map is obtained from the universal property, not selected
from an existence assertion about exterior-algebra equivalences. -/
def exterior : ExteriorAlgebra R M →ₐ[R] ExteriorAlgebra S (S ⊗[R] M) :=
  ExteriorAlgebra.lift R ⟨generators R S M, by
    intro m
    exact ExteriorAlgebra.ι_sq_zero (R := S) ((1 : S) ⊗ₜ[R] m)⟩

variable (N : Type u) [AddCommGroup N] [Module R N]
variable [Module.Finite R M] [Module.Projective R M]
variable [Module.Finite R N] [Module.Projective R N]

end DeterminantScalarChange
