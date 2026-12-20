/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.Localization.Free
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.MvPolynomial.Localization

/-!
# Modules on Polynomial Generic Fibers

This leaf fixes the coefficient-fraction-field action on the generic-fiber
localization of a multivariate polynomial module.  The action and its free
module instance are scoped because the localized carrier also has its direct
polynomial-localization scalar presentation.

@stack 051T
-/

@[expose] public section

universe u v w

namespace MvPolynomial.Localization

variable {σ : Type u} {A : Type v} [CommRing A] [IsDomain A]
variable {N : Type w} [AddCommGroup N] [Module (MvPolynomial σ A) N]

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- Tag `051T`: the coefficient fraction field acts on the generic-fiber
localization of a polynomial module by restriction of scalars. -/
@[reducible, stacks 051T "polynomial generic-fiber module action"]
noncomputable def genericFiberModule :
    Module (Localization (nonZeroDivisors A))
      (LocalizedModule
        (Algebra.algebraMapSubmonoid (MvPolynomial σ A) (nonZeroDivisors A)) N) :=
  Module.compHom
    (LocalizedModule
      (Algebra.algebraMapSubmonoid (MvPolynomial σ A) (nonZeroDivisors A)) N)
    (algebraMap (Localization (nonZeroDivisors A))
      (Localization
        (Algebra.algebraMapSubmonoid (MvPolynomial σ A) (nonZeroDivisors A))))

end MvPolynomial.Localization

/-! The generic-fiber scalar presentation is enabled only together with the
other normalized multivariate-polynomial localization actions. -/

section

open scoped MvPolynomial.Localization

variable {σ : Type u} {A : Type v} [CommRing A] [IsDomain A]
variable {N : Type w} [AddCommGroup N] [Module (MvPolynomial σ A) N]

attribute [local instance] MvPolynomial.algebraMvPolynomial

end
