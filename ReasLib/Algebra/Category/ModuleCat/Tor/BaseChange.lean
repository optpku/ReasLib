/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Tor.TensorAction
public import ReasLib.RingTheory.Algebra.TensorProduct.RightAlgebra
import Mathlib.Tactic.CrossRefAttribute

/-!
# Flat Base Change for `Tor` over Tensor-Product Algebras

@stack 08HW

This leaf owns the source-faithful flat base-change comparison

`Tor_n^R(A, B) ⊗[A ⊗[R] B] (A' ⊗[R'] B') ⟶ Tor_n^{R'}(A', B')`.

The source and target `Tor` objects use the canonical tensor-product algebra
actions from `ModuleCat.Tor.TensorAction`.  The comparison is concrete; only
its linearity and invertibility laws are deferred.
-/

@[expose] public section

open CategoryTheory Algebra.TensorProduct
open scoped TensorProduct Algebra.TensorProduct.Right

universe u

noncomputable section

namespace CategoryTheory.ModuleCat.Tor.Flat.BaseChange

variable {R R' A B A' B' : Type u}
variable [CommRing R] [CommRing R'] [CommRing A] [CommRing B]
variable [CommRing A'] [CommRing B']
variable [Algebra R R'] [Algebra R A] [Algebra R B]
variable [Algebra R' A'] [Algebra R' B']

/-- The tensor-product algebra acting on the source `Tor` object. -/
@[stacks 08HW "source tensor-product algebra for Tor base change"]
abbrev sourceRing := A ⊗[R] B

/-- The tensor-product algebra acting on the target `Tor` object. -/
@[stacks 08HW "target tensor-product algebra for Tor base change"]
abbrev targetRing := A' ⊗[R'] B'

/-- The canonical map `R → A' ⊗[R'] B'` through `R'`. -/
@[stacks 08HW "base-ring map for the target Tor algebra"]
noncomputable def targetBaseRingHom : R →+* targetRing (R' := R') (A' := A') (B' := B') :=
  (algebraMap R' (targetRing (R' := R') (A' := A') (B' := B'))).comp (algebraMap R R')

/-- The map `A → A' ⊗[R'] B'` induced by `A ⊗[R] R' → A'`. -/
@[stacks 08HW "left-factor map for Tor base change"]
noncomputable def leftRingHom (aMap : A ⊗[R] R' →ₐ[R'] A') :
    A →+* targetRing (R' := R') (A' := A') (B' := B') :=
  (includeLeft : A' →ₐ[R'] targetRing (R' := R') (A' := A') (B' := B')).toRingHom.comp <|
    aMap.toRingHom.comp (includeLeft : A →ₐ[R] A ⊗[R] R').toRingHom

/-- The map `B → A' ⊗[R'] B'` induced by `R' ⊗[R] B → B'`. -/
@[stacks 08HW "right-factor map for Tor base change"]
noncomputable def rightRingHom (bMap : R' ⊗[R] B →ₐ[R'] B') :
    B →+* targetRing (R' := R') (A' := A') (B' := B') :=
  (includeRight : B' →ₐ[R'] targetRing (R' := R') (A' := A') (B' := B')).toRingHom.comp <|
    bMap.toRingHom.comp (includeRight : B →ₐ[R] R' ⊗[R] B).toRingHom

/-- The first-variable map after flat extension from `R` to `R'`. -/
@[stacks 08HW "first-variable Tor map after flat base change"]
noncomputable def leftHom (aMap : A ⊗[R] R' →ₐ[R'] A') :
    (ModuleCat.extendScalars (algebraMap R R')).obj (ModuleCat.of R A) ⟶ ModuleCat.of R' A' :=
  (ModuleCat.ExtendScalars.tensorIso (R := R) (S := R') (ModuleCat.of R A)).hom ≫
    ModuleCat.ofHom
      (aMap.comp (Algebra.TensorProduct.commRight R R' A).toAlgHom).toLinearMap

/-- The second-variable map after flat extension from `R` to `R'`. -/
@[stacks 08HW "second-variable Tor map after flat base change"]
noncomputable def rightHom (bMap : R' ⊗[R] B →ₐ[R'] B') :
    (ModuleCat.extendScalars (algebraMap R R')).obj (ModuleCat.of R B) ⟶ ModuleCat.of R' B' :=
  (ModuleCat.ExtendScalars.tensorIso (R := R) (S := R') (ModuleCat.of R B)).hom ≫
    ModuleCat.ofHom bMap.toLinearMap

/-- After flat base change, functoriality of `Tor` in both arguments reaches
`Tor_n^{R'}(A', B')`. -/
@[stacks 08HW "two-variable tail of the Tor base-change comparison"]
noncomputable def tail
    (aMap : A ⊗[R] R' →ₐ[R'] A') (bMap : R' ⊗[R] B →ₐ[R'] B') (n : ℕ) :
    (((CategoryTheory.Tor (ModuleCat R') n).obj
      ((ModuleCat.extendScalars (algebraMap R R')).obj (ModuleCat.of R A))).obj
        ((ModuleCat.extendScalars (algebraMap R R')).obj (ModuleCat.of R B))) ⟶
      ModuleCat.Tor.TensorAction.underlying (R := R') (A := A') (B := B') n :=
  ((CategoryTheory.Tor (ModuleCat R') n).map
      (leftHom (R := R) (R' := R') (A := A) (A' := A') aMap)).app
        ((ModuleCat.extendScalars (algebraMap R R')).obj (ModuleCat.of R B)) ≫
    ((CategoryTheory.Tor (ModuleCat R') n).obj (ModuleCat.of R' A')).map
      (rightHom (R := R) (R' := R') (B := B) (B' := B') bMap)

/-- The underlying `R'`-linear comparison before imposing the
`A' ⊗[R'] B'`-module structure. -/
@[stacks 08HW "underlying linear Tor base-change comparison"]
noncomputable def initialComparison
    (hflat : (algebraMap R R').Flat)
    (aMap : A ⊗[R] R' →ₐ[R'] A') (bMap : R' ⊗[R] B →ₐ[R'] B') (n : ℕ) :
    (ModuleCat.extendScalars (algebraMap R R')).obj
        (ModuleCat.Tor.TensorAction.underlying (R := R) (A := A) (B := B) n) ⟶
      ModuleCat.Tor.TensorAction.underlying (R := R') (A := A') (B := B') n :=
  ModuleCat.Tor.Flat.baseChange (algebraMap R R') hflat
      (ModuleCat.of R A) (ModuleCat.of R B) n ≫
    tail (R := R) (R' := R') (A := A) (B := B) (A' := A') (B' := B') aMap bMap n

/-- The adjoint of the underlying `R'`-linear comparison, before checking
linearity over `A ⊗[R] B`. -/
@[stacks 08HW "raw adjoint of the Tor base-change comparison"]
noncomputable def rawAdjoint
    (hflat : (algebraMap R R').Flat)
    (aMap : A ⊗[R] R' →ₐ[R'] A') (bMap : R' ⊗[R] B →ₐ[R'] B') (n : ℕ) :
    ModuleCat.Tor.TensorAction.underlying (R := R) (A := A) (B := B) n ⟶
      (ModuleCat.restrictScalars (algebraMap R R')).obj
        (ModuleCat.Tor.TensorAction.underlying (R := R') (A := A') (B := B') n) :=
  (ModuleCat.extendRestrictScalarsAdj (algebraMap R R')).homEquiv _ _
    (initialComparison (R := R) (R' := R') (A := A) (B := B) (A' := A') (B' := B')
      hflat aMap bMap n)

/-- The carrier function of the raw adjoint comparison. -/
@[stacks 08HW "carrier of the raw Tor base-change adjoint"]
noncomputable def rawAdjointFunction
    (hflat : (algebraMap R R').Flat)
    (aMap : A ⊗[R] R' →ₐ[R'] A') (bMap : R' ⊗[R] B →ₐ[R'] B') (n : ℕ) :
    ModuleCat.Tor.TensorAction.underlying (R := R) (A := A) (B := B) n →
      ModuleCat.Tor.TensorAction.underlying (R := R') (A := A') (B := B') n :=
  (rawAdjoint (R := R) (R' := R') (A := A) (B := B) (A' := A') (B' := B')
    hflat aMap bMap n).hom

end CategoryTheory.ModuleCat.Tor.Flat.BaseChange
