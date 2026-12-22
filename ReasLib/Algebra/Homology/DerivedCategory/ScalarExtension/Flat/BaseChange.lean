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
import ReasLib.Tactic.StacksAttribute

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

add_to_stacks 0DJD "source ring of a flat tensor-product square" TensorProduct

run_cmd do
  Mathlib.CrossRef.addTagEntry ``TensorProduct .stacks "0DJD"
    "target ring of a flat tensor-product square"

run_cmd do
  Mathlib.CrossRef.addTagEntry ``TensorProduct .stacks "0DJD"
    "left intermediate ring in flat base change"

run_cmd do
  Mathlib.CrossRef.addTagEntry ``TensorProduct .stacks "0DJD"
    "right intermediate ring in flat base change"

/-- The left factor map `A → A' ⊗[R'] B'`, viewed as an `R`-algebra map. -/
@[stacks 0DJD "left factor map in flat base change"]
noncomputable def leftFactorMap : A →ₐ[R] (A' ⊗[R'] B') :=
  ((includeLeft : A' →ₐ[R'] (A' ⊗[R'] B')).restrictScalars R).comp
    (IsScalarTower.toAlgHom R A A')

/-- The right factor map `B → A' ⊗[R'] B'` induced by a map on the normalized right factor. -/
@[stacks 0DJD "right factor map in flat base change"]
noncomputable def rightFactorMap (bMap : (R' ⊗[R] B) →ₐ[R'] B') :
    B →ₐ[R] (A' ⊗[R'] B') :=
  ((includeRight : B' →ₐ[R'] (A' ⊗[R'] B')).restrictScalars R).comp
    ((bMap.restrictScalars R).comp
      (includeRight : B →ₐ[R] (R' ⊗[R] B)))

/-- The explicit tensor-product ring map in the base-change square. -/
@[stacks 0DJD "tensor-product ring map in flat base change"]
noncomputable def productMap
    (bMap : (R' ⊗[R] B) →ₐ[R'] B') :
    (A ⊗[R] B) →+*
      (A' ⊗[R'] B') :=
  (@Algebra.TensorProduct.productMap R (A' ⊗[R'] B')
      A B inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance
      (leftFactorMap (A := A) (A' := A') (B' := B'))
      (rightFactorMap (B := B) (B' := B') bMap)).toRingHom

/-- The left factor map used in the source flatness hypothesis. -/
@[stacks 0DJD "left tensor-product base-change map"]
noncomputable def leftBaseChangeMap :
    (A ⊗[R] R') →ₐ[R] A' :=
  Algebra.TensorProduct.productMap
    (IsScalarTower.toAlgHom R A A')
    (IsScalarTower.toAlgHom R R' A')

end CategoryTheory.ModuleCat.DerivedExtension.FlatBaseChange
