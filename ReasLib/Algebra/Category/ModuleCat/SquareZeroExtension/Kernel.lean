/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.RingHom
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.TensorProduct.Basic
public import ReasLib.RingTheory.RingHom.SquareZero
import Mathlib.Tactic.CrossRefAttribute

/-!
# Kernel of a square-zero ring homomorphism as a module over the target

The kernel of a square-zero surjection `f : R' →+* R` is canonically an `R`-module, since
`I^2 = ⊥` makes `I` an `(R' ⧸ I)`-module and `R' ⧸ I ≃+* R`.  Base change along `R' →+* S'`
produces the comparison `I ⊗[R] S ⟶ J` with `S = S' ⊗[R'] R` and `J = ker(S' → S)`.
-/

@[expose] public section

open TensorProduct

noncomputable section

universe u

namespace ModuleCat.SquareZeroExtension

variable {R' R : Type u} [CommRing R'] [CommRing R]

variable {S' : Type u} [CommRing S']

/-- The base-changed target `S' ⊗[R'] R` of a square-zero extension along `R' →+* S'`. -/
abbrev tensorCodomain (f : R' →+* R) (g : R' →+* S') : Type u :=
  @TensorProduct R' _ S' R _ _ g.toAlgebra.toModule f.toAlgebra.toModule

/-- The commutative ring structure on `S' ⊗[R'] R`. -/
instance instCommRing_tensorCodomain (f : R' →+* R) (g : R' →+* S') :
    CommRing (tensorCodomain f g) :=
  @Algebra.TensorProduct.instCommRing R' S' R _ _ g.toAlgebra _ f.toAlgebra

/-- The canonical ring map `S' →+* S' ⊗[R'] R`. -/
def tensorCodomainRingHom (f : R' →+* R) (g : R' →+* S') :
    S' →+* tensorCodomain f g :=
  @Algebra.TensorProduct.includeLeftRingHom R' S' R _ _ g.toAlgebra _ f.toAlgebra

/-- The canonical ring map `R →+* S' ⊗[R'] R`. -/
def tensorCodomainIncludeRight (f : R' →+* R) (g : R' →+* S') :
    R →+* tensorCodomain f g :=
  @AlgHom.toRingHom R' R (tensorCodomain f g) _ _ _
    f.toAlgebra
    (@Algebra.TensorProduct.instAlgebra R' S' R _ _ g.toAlgebra _ f.toAlgebra)
    (@Algebra.TensorProduct.includeRight R' S' R _ _ g.toAlgebra _ f.toAlgebra)

/-- The `R`-algebra structure on `S' ⊗[R'] R` via the right tensor factor. -/
instance instAlgebra_tensorCodomain (f : R' →+* R) (g : R' →+* S') :
    Algebra R (tensorCodomain f g) :=
  (tensorCodomainIncludeRight f g).toAlgebra

end ModuleCat.SquareZeroExtension
