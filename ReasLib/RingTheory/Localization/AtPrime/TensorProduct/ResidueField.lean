/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Algebra.TensorProduct.RingHom
public import ReasLib.RingTheory.LocalRing.ResidueField.Map
public import ReasLib.RingTheory.Localization.AtPrime.TensorProduct

@[expose] public section

/-!
# Tensor maps through the residue field of a tensor prime

This leaf owns the canonical tensor-product map obtained from a map out of the
residue field at a tensor prime.  Its restriction formulas and kernel
corollaries are independent of strict henselizations and common-field models.

@stack 0GIP
-/

open scoped TensorProduct Algebra.TensorProduct.Right

universe u v w x

namespace Localization.AtPrime.TensorProduct.ResidueField

section

variable {A : Type u} {B : Type v} {C : Type w} {K : Type x}
variable [CommRing A] [CommRing B] [CommRing C]
variable [Algebra A B] [Algebra A C]
variable {pD : Ideal (B ⊗[A] C)} [pD.IsPrime]

section Map

variable [Semiring K]

/-- Tag 0GIP: compose a map from the residue field at a tensor prime with the
canonical map from the tensor product to that residue field. -/
@[stacks 0GIP "tensor-prime residue-field map"]
noncomputable def tensorMap (map : pD.ResidueField →+* K) : B ⊗[A] C →+* K :=
  map.comp (algebraMap (B ⊗[A] C) pD.ResidueField)

section Left

variable {pB : Ideal B} [pB.IsPrime] [pD.LiesOver pB]

end Left

section Right

variable {pC : Ideal C} [pC.IsPrime] [pD.LiesOver pC]

end Right

section Base

variable {pA : Ideal A} [pA.IsPrime]
variable {pB : Ideal B} [pB.IsPrime] [pB.LiesOver pA] [pD.LiesOver pB]

end Base

end Map

section Lift

variable [CommRing K]

end Lift

section FieldLift

variable [Field K]

end FieldLift

section Kernel

variable [Semiring K] [Nontrivial K]

section Left

variable {pB : Ideal B} [pB.IsPrime] [pD.LiesOver pB]

end Left

section Right

variable {pC : Ideal C} [pC.IsPrime] [pD.LiesOver pC]

end Right

section Base

variable {pA : Ideal A} [pA.IsPrime]
variable {pB : Ideal B} [pB.IsPrime] [pB.LiesOver pA] [pD.LiesOver pB]

end Base

end Kernel

end

end Localization.AtPrime.TensorProduct.ResidueField
