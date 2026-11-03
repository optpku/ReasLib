/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.DifferentialOperator.DeRham
public import ReasLib.LinearAlgebra.Quotient.Descent

/-!
# Descent of Exterior-Power de Rham Families

@stack 07HY

This leaf constructs a degree-raising exterior-power family on the target of a
surjective linear map when the source family preserves the induced kernels.
It is independent of Kähler differentials and specializes to them through
`LinearMap.compDer`.
-/

@[expose] public section

universe u v

namespace DifferentialOperator.DeRham

section

variable {R : Type u} {S : Type v} {M : Type v} {N : Type v}
variable [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]
variable [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]

namespace KernelCondition

end KernelCondition

namespace Family

end Family

end

end DifferentialOperator.DeRham
