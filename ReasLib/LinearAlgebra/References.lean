/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Data/Matrix/Basis.lean
  StacksCore/LinearAlgebra/BilinearMap.lean
  StacksCore/LinearAlgebra/Dimension/Finrank.lean
  StacksCore/LinearAlgebra/Dimension/Free.lean
  StacksCore/LinearAlgebra/FiniteDimensional/Basic.lean
  StacksCore/LinearAlgebra/InvariantBasisNumber.lean
  StacksCore/LinearAlgebra/Matrix/Charpoly/LinearMap.lean
  StacksCore/LinearAlgebra/Matrix/Ideal.lean
-/

module

public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
public import Mathlib.LinearAlgebra.Matrix.Ideal
import ReasLib.Tactic.StacksAttribute

/-! # Stacks Project references for dimension, bilinear maps and matrices -/

add_to_stacks 00CW LinearMap.mk₂

add_to_stacks 05BT LinearMap.exists_monic_and_aeval_eq_zero

add_to_stacks 05G7 LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero

add_to_stacks 073Z Module.finrank

add_to_stacks 074A FiniteDimensional.finiteDimensional_subalgebra

add_to_stacks 074D "3" Matrix.subringCenter_eq_scalar_map
add_to_stacks 074D "2" TwoSidedIdeal.orderIsoMatrix

add_to_stacks 09G3 Module.finrank

add_to_stacks 09G9 Module.finrank_mul_finrank

add_to_stacks 0FJ7 invariantBasisNumber_of_nontrivial_of_commRing
