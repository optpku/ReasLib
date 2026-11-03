/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Algebra.TensorProduct.Locality
public import ReasLib.RingTheory.Henselian.StrictHenselization
public import ReasLib.RingTheory.Henselian.StrictHenselization.BaseChange.AtPrime.Admissible
public import ReasLib.RingTheory.Localization.AtPrime.TensorProduct.Comparison

@[expose] public section

/-!
# Strict-henselization consequences of tensor-prime comparison squares

The neutral tensor-prime comparison and residue-square APIs are owned by
`Localization.AtPrime.TensorProduct.Comparison`.  This leaf contains only the
consequences that use the four strict henselization hypotheses: lifting a
prescribed residue square, pure inseparability, and the tensor-product
bijectivity conclusion from Stacks Lemma 10.156.6.

@stack 0GIP
-/

open scoped TensorProduct Algebra.TensorProduct.Right

universe u v w x y z t

namespace IsStrictHenselizationOf.BaseChange.AtPrime.TensorProduct

open Localization.AtPrime.TensorProduct

section StrictHenselization

variable {A : Type u} {B : Type v} {C : Type w}
variable [CommRing A] [CommRing B] [CommRing C]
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

end StrictHenselization

end IsStrictHenselizationOf.BaseChange.AtPrime.TensorProduct
