/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/LinearAlgebra/DirectSum/TensorProduct.lean
  StacksCore/LinearAlgebra/PiTensorProduct/Basic.lean
  StacksCore/LinearAlgebra/TensorProduct/Basic.lean
  StacksCore/LinearAlgebra/TensorProduct/Associator.lean
  StacksCore/LinearAlgebra/TensorProduct/DirectLimit.lean
  StacksCore/LinearAlgebra/TensorProduct/RightExactness.lean
  StacksCore/RingTheory/TensorProduct/Basic.lean
  StacksCore/RingTheory/TensorProduct/Finite.lean
-/

module

public import Mathlib.LinearAlgebra.DirectSum.TensorProduct
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.DirectLimit
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.TensorProduct.Basic
public import ReasLib.Algebra.Module.FinitePresentation.TensorProduct
import ReasLib.Tactic.StacksAttribute

/-! # Tensor products and finite presentation in the Stacks Project

These references attach to results already available in the imported modules.
-/

add_to_stacks 00CY TensorProduct.directSumLeft

add_to_stacks 00CZ PiTensorProduct.lift
add_to_stacks 00CZ PiTensorProduct.lift.unique

add_to_stacks 00CX TensorProduct.lift
add_to_stacks 00CX TensorProduct.lift.unique
add_to_stacks 00CY TensorProduct.comm
add_to_stacks 05G4 TensorProduct

add_to_stacks 00CY TensorProduct.lid
add_to_stacks 00D0 TensorProduct.assoc
add_to_stacks 00DE TensorProduct.lift.equiv

add_to_stacks 00DD TensorProduct.directLimitLeft

add_to_stacks 00DF rTensor_exact
add_to_stacks 00DF LinearMap.rTensor_surjective

add_to_stacks 05DQ "`Hom_R(M, N_R) = Hom_S(S ⊗_R M, N)`, as an `S`-linear equivalence. The tag
  writes the tensor product in the other order." LinearMap.liftBaseChangeEquiv

/- The existing finite presentation instance carries 05BS (2). -/
add_to_stacks 074G "part 1" Module.Finite.tensorProduct
add_to_stacks 074H "part 1" Module.Finite.tensorProduct
add_to_stacks 05BS "part 1" Module.Finite.tensorProduct
