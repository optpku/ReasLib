/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import ReasLib.Algebra.Category.ModuleCat.TensorAlgebra

/-!
# Tensor algebras and restriction of scalars

This file bundles the tensor-algebra map induced by a morphism whose target is a module over a
different commutative ring.  The public module morphism lands in Mathlib's bundled
`ModuleCat.restrictScalars`, so no competing scalar action is exposed to downstream users.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace ModuleCat.tensorAlgebra

variable {R S T : Type u}
variable [CommRing R] [CommRing S] [CommRing T]

/-- The multiplicative tensor-algebra map along a scalar restriction.

The local instances in the implementation are forced by `TensorAlgebra.lift`: its target must
temporarily be viewed as an `R`-algebra and `N` as an `R`-module in the scalar tower
`R → S → N`.  They are definitionally the actions owned by `φ` and do not occur in the public
type. -/
noncomputable def mapRestrictScalarsRingHom (φ : R →+* S)
    {M : ModuleCat.{v} R} {N : ModuleCat.{v} S}
    (f : M ⟶ (ModuleCat.restrictScalars φ).obj N) :
    TensorAlgebra R M →+* TensorAlgebra S N :=
  -- Local instance justification (defeq pin): expose the `R`-algebra selected by `φ` to `lift`.
  letI : Algebra R S := φ.toAlgebra
  -- Local instance justification (defeq pin): use the scalar action bundled by `restrictScalars φ`.
  letI : Module R N := Module.compHom N φ
  -- Local instance justification (defeq pin): connect the preceding two canonical scalar actions.
  letI : IsScalarTower R S N :=
    @IsScalarTower.of_compHom R S N _ _ φ.toAlgebra _
  (TensorAlgebra.lift R
    (((TensorAlgebra.ι S : N →ₗ[S] TensorAlgebra S N).restrictScalars R).comp f.hom)).toRingHom

end ModuleCat.tensorAlgebra
