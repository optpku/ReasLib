/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Tor.BaseChange
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Flat
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Homology
import Mathlib.Tactic.CrossRefAttribute

/-!
# Flat tensor-product base change

@stack 0DJD

This leaf records the explicit ring maps and the derived-homology comparison used in
Lemma 15.61.5.  The tensor-product maps are concrete; flatness and invertibility are
separate proposition-valued statements.
-/

@[expose] public section

open CategoryTheory Algebra.TensorProduct
open scoped TensorProduct

universe u

noncomputable section

namespace CategoryTheory.ModuleCat.DerivedExtension.FlatBaseChange

variable {R R' A B A' B' : Type u}
variable [CommRing R] [CommRing R'] [CommRing A] [CommRing B]
variable [CommRing A'] [CommRing B']
variable [Algebra R R'] [Algebra R A] [Algebra R B]
variable [Algebra R' A'] [Algebra R' B']
variable [Algebra R A'] [Algebra A A'] [IsScalarTower R A A']
variable [IsScalarTower R R' A'] [Algebra R B'] [IsScalarTower R R' B']
variable [Module.Flat R R']

/-- The source tensor-product ring in the flat base-change square. -/
@[stacks 0DJD "source ring of a flat tensor-product square"]
abbrev sourceRing : Type u := A ⊗[R] B

/-- The target tensor-product ring in the flat base-change square. -/
@[stacks 0DJD "target ring of a flat tensor-product square"]
abbrev targetRing : Type u := A' ⊗[R'] B'

/-- The intermediate left base-change ring. -/
@[stacks 0DJD "left intermediate ring in flat base change"]
abbrev leftBaseRing : Type u := A ⊗[R] R'

/-- The intermediate right base-change ring. -/
@[stacks 0DJD "right intermediate ring in flat base change"]
abbrev rightBaseRing : Type u := R' ⊗[R] B

/-- The left factor map `A → A' ⊗[R'] B'`, viewed as an `R`-algebra map. -/
@[stacks 0DJD "left factor map in flat base change"]
noncomputable def leftFactorMap : A →ₐ[R] targetRing (R' := R') (A' := A') (B' := B') :=
  ((includeLeft : A' →ₐ[R'] targetRing (R' := R') (A' := A') (B' := B')).restrictScalars R).comp
    (IsScalarTower.toAlgHom R A A')

/-- The right factor map `B → A' ⊗[R'] B'` induced by a map on the normalized right factor. -/
@[stacks 0DJD "right factor map in flat base change"]
noncomputable def rightFactorMap (bMap : rightBaseRing (R := R) (R' := R') (B := B) →ₐ[R'] B') :
    B →ₐ[R] targetRing (R' := R') (A' := A') (B' := B') :=
  ((includeRight : B' →ₐ[R'] targetRing (R' := R') (A' := A') (B' := B')).restrictScalars R).comp
    ((bMap.restrictScalars R).comp
      (includeRight : B →ₐ[R] rightBaseRing (R := R) (R' := R') (B := B)))

/-- The explicit tensor-product ring map in the base-change square. -/
@[stacks 0DJD "tensor-product ring map in flat base change"]
noncomputable def productMap
    (bMap : rightBaseRing (R := R) (R' := R') (B := B) →ₐ[R'] B') :
    sourceRing (R := R) (A := A) (B := B) →+*
      targetRing (R' := R') (A' := A') (B' := B') :=
  (@Algebra.TensorProduct.productMap R (targetRing (R' := R') (A' := A') (B' := B'))
      A B inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance
      (leftFactorMap (A := A) (A' := A') (B' := B'))
      (rightFactorMap (B := B) (B' := B') bMap)).toRingHom

/-- The left factor map used in the source flatness hypothesis. -/
@[stacks 0DJD "left tensor-product base-change map"]
noncomputable def leftBaseChangeMap :
    leftBaseRing (R := R) (R' := R') (A := A) →ₐ[R] A' :=
  Algebra.TensorProduct.productMap
    (IsScalarTower.toAlgHom R A A')
    (IsScalarTower.toAlgHom R R' A')

end CategoryTheory.ModuleCat.DerivedExtension.FlatBaseChange
