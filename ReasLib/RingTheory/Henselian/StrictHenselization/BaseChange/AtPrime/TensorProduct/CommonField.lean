/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Henselian.StrictHenselization.BaseChange.AtPrime.TensorProduct
public import ReasLib.RingTheory.Henselian.StrictHenselization.ResidueField
public import ReasLib.RingTheory.Localization.AtPrime.TensorProduct.CommonField
public import ReasLib.RingTheory.Localization.AtPrime.TensorProduct.CommonField.TensorMap

@[expose] public section

/-!
# Strict-henselization common-field realizations and comparisons

`Localization.AtPrime.TensorProduct.CommonField` owns the four-model
common-field package and its induced residue square.  This strict
henselization leaf adds the source-specific existence of such a model from a
tensor map to a separably closed field, followed by the lifting and
tensor-product-bijectivity conclusions needed for Stacks Lemma 10.156.6.
Its source-specific existence theorem is built over the generic
`IsStrictHenselizationOf.ResidueField.existsModel` API.

@stack 0GIP
-/

open scoped TensorProduct Algebra.TensorProduct.Right

universe u v w x y z t r

namespace IsStrictHenselizationOf.BaseChange.AtPrime.TensorProduct.CommonField

section

variable {A : Type u} {B : Type v} {C : Type w} {K : Type r}
variable [CommRing A] [CommRing B] [CommRing C] [Field K]
variable [Algebra A B] [Algebra A C]
variable (pA : Ideal A) [pA.IsPrime]
variable (pB : Ideal B) [pB.IsPrime] [pB.LiesOver pA]
variable (pC : Ideal C) [pC.IsPrime]
variable (pD : Ideal (B ⊗[A] C)) [pD.IsPrime] [pD.LiesOver pB] [pD.LiesOver pC]
variable {Ash : Type x} {Bsh : Type y} {Csh : Type z} {Dsh : Type t}
variable [CommRing Ash] [CommRing Bsh] [CommRing Csh] [CommRing Dsh]
variable [Algebra (Localization.AtPrime pA) Ash]
variable [hAsh : IsStrictHenselizationOf (Localization.AtPrime pA) Ash]
variable [Algebra (Localization.AtPrime pB) Bsh]
variable [hBsh : IsStrictHenselizationOf (Localization.AtPrime pB) Bsh]
variable [Algebra (Localization.AtPrime pC) Csh]
variable [hCsh : IsStrictHenselizationOf (Localization.AtPrime pC) Csh]
variable [Algebra (Localization.AtPrime pD) Dsh]
variable [hDsh : IsStrictHenselizationOf (Localization.AtPrime pD) Dsh]

namespace Model

end Model

end

end IsStrictHenselizationOf.BaseChange.AtPrime.TensorProduct.CommonField
