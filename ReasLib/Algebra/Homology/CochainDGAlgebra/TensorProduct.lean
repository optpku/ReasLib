/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom
public import ReasLib.Algebra.Category.ModuleCat.TensorProduct
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Homology.Bifunctor
public import Mathlib.CategoryTheory.Limits.Shapes.Countable

/-!
# Tensor Products of Cochain Differential Graded Algebras

This file owns the Koszul tensor product of cochain differential graded algebras.  Its underlying
complex is the canonical total tensor complex.  On homogeneous pure tensors its multiplication is

`(a ⊗ b) * (a' ⊗ b') = (-1)^(deg b * deg a') (a * a') ⊗ (b * b')`.

The construction is functorial in both algebra variables.
-/

@[expose] public section

noncomputable section

universe u v w v₁ v₂

open CategoryTheory
open ComplexShape HomologicalComplex
open scoped TensorProduct

namespace CochainDGAlgebra

variable {R : Type u} [CommRing R]

namespace Tensor

variable (A : CochainDGAlgebra.{u, v} R) (B : CochainDGAlgebra.{u, w} R)

/-- The ground-ring tensor product of two homogeneous terms in possibly different carrier
universes. -/
@[stacks 065W "homogeneous module tensor for the DGA tensor product"]
abbrev baseTensor (M : ModuleCat.{v₁} R) (N : ModuleCat.{v₂} R) :
    ModuleCat.{max v₁ v₂} R :=
  ModuleCat.TensorProduct.obj R M N

/-- Homogeneous DGA multiplication as a morphism out of a module tensor product. -/
@[stacks 065W "homogeneous multiplication map for the DGA tensor product"]
abbrev mulHom (C : CochainDGAlgebra.{u, v} R) (p q : ℤ) :
    baseTensor (R := R) (C.X p) (C.X q) ⟶ C.X (p + q) :=
  ModuleCat.TensorProduct.lift R (C.mul p q)

/-- The four-factor shuffle which exchanges the two middle homogeneous factors and inserts the
Koszul sign. -/
@[stacks 065W "Koszul shuffle for the DGA tensor product"]
def koszulShuffle (p q p' q' : ℤ) :
    baseTensor (R := R)
        (baseTensor (R := R) (A.X p) (B.X q))
        (baseTensor (R := R) (A.X p') (B.X q')) ⟶
      baseTensor (R := R)
        (baseTensor (R := R) (A.X p) (A.X p'))
        (baseTensor (R := R) (B.X q) (B.X q')) :=
  ModuleCat.TensorProduct.koszulShuffle R
    (A.X p) (B.X q) (A.X p') (B.X q') q p'

end Tensor

/- The reusable notation for the Koszul tensor product of cochain DGAs over `R`. -/
set_option quotPrecheck false in
scoped[TensorProduct] notation:70 A:70 " ⊗[" R:70 "] " B:71 =>
  @CochainDGAlgebra.tensorProduct R _ A B

variable (A : CochainDGAlgebra.{u, v} R) (B : CochainDGAlgebra.{u, w} R)

namespace Tensor

end Tensor

namespace Tensor

variable (A : CochainDGAlgebra.{u, v} R)

end Tensor

namespace Hom

variable {A A' C : CochainDGAlgebra.{u, v} R}
  {B B' C' : CochainDGAlgebra.{u, w} R}

end Hom

namespace Tensor

end Tensor

end CochainDGAlgebra
