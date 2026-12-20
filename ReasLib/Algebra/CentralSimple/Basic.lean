/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Source: https://github.com/AxiomMath/Stacks
-/

module

public import ReasLib.RingTheory.SimpleRing.TensorProduct
public import ReasLib.Algebra.Central.TensorProduct
public import Mathlib.Algebra.Central.Matrix
public import Mathlib.LinearAlgebra.Matrix.Unique
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.SimpleRing.Matrix

/-! # Centrality of coefficient algebras and tensor products of matrix presentations

Centrality descends to the coefficients for any nonempty finite matrix index.
The tensor product of a matrix algebra with another algebra is a matrix algebra
over their tensor product.
-/

@[expose] public section

open Matrix
open scoped TensorProduct

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Algebra/Central/Matrix.lean
-/

namespace Algebra.IsCentral

/-- If a matrix algebra `Matrix n n D` is central over `K`, then so is `D`: a central `d : D`
gives a central scalar matrix, which is therefore in the image of `K`, and comparing a
diagonal entry exhibits `d` in the image of `K`. -/
theorem of_matrix {K D : Type*} [CommSemiring K] [Semiring D] [Algebra K D]
    (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n]
    [h : Algebra.IsCentral K (Matrix n n D)] : Algebra.IsCentral K D where
  out d hd := by
    obtain ⟨i⟩ := ‹Nonempty n›
    have hscalar : Matrix.scalar n d ∈ Subalgebra.center K (Matrix n n D) :=
      Subalgebra.mem_center_iff.mpr fun M =>
        (Matrix.scalar_commute d
          (fun r => (Subalgebra.mem_center_iff.mp hd r).symm) M).symm
    obtain ⟨c, hc⟩ := Algebra.mem_bot.mp (h.out hscalar)
    exact Algebra.mem_bot.mpr ⟨c, by
      simpa [Matrix.algebraMap_matrix_apply] using congrFun (congrFun hc i) i⟩

end Algebra.IsCentral

variable {k A A' : Type*} [Field k] [Ring A] [Ring A'] [Algebra k A] [Algebra k A']

/-- Tensoring a matrix presentation of `A` with `A'` yields a matrix presentation over
`K ⊗[k] A'`. -/
def CSA.tensorProductMatrixEquiv
    {n : ℕ} {K : Type*} [Ring K] [Algebra k K]
    (e : A ≃ₐ[k] Matrix (Fin n) (Fin n) K) :
    A ⊗[k] A' ≃ₐ[k] Matrix (Fin n) (Fin n) (K ⊗[k] A') :=
  let eA' : A' ≃ₐ[k] Matrix (Fin 1) (Fin 1) A' :=
    ((reindexAlgEquiv k A' finOneEquiv).trans uniqueAlgEquiv).symm
  let eTensor :
      A ⊗[k] A' ≃ₐ[k] Matrix (Fin n) (Fin n) K ⊗[k] Matrix (Fin 1) (Fin 1) A' :=
    Algebra.TensorProduct.congr e eA'
  let eKronecker :
      Matrix (Fin n) (Fin n) K ⊗[k] Matrix (Fin 1) (Fin 1) A' ≃ₐ[k]
        Matrix (Fin n × Fin 1) (Fin n × Fin 1) (K ⊗[k] A') :=
    Matrix.kroneckerTMulAlgEquiv (Fin n) (Fin 1) k k K A'
  -- First replace both factors by matrix models, then use the Kronecker tensor equivalence.
  eTensor.trans <| eKronecker.trans <| reindexAlgEquiv k (K ⊗[k] A')
    (finProdFinEquiv.trans (finCongr (Nat.mul_one n)))
