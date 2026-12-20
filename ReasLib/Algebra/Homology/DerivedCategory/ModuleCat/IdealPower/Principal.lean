/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.End.Power
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.Quotient
public import ReasLib.Algebra.Module.Torsion.Stability
public import ReasLib.CategoryTheory.DerivedCategory.Limit.MilnorTriangle
public import ReasLib.RingTheory.Ideal.Principal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Principal-power two-term towers

For `f : A`, this file specializes the categorical endomorphism-power tower to multiplication by
`f` on the regular `A`-module.  It also connects stabilization of the source's `f`-power torsion
submodules to the fixed-cutoff pro-isomorphism criterion.

@stack 091X
@stack 0923
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.PrincipalPower

variable {A : Type u} [CommRing A]

/-- Multiplication by `f` as an endomorphism of the regular `A`-module. -/
@[stacks 091X "principal multiplication endomorphism"]
noncomputable def mulEnd (f : A) : End (ModuleCat.of A A) :=
  CategoryTheory.End.of (ModuleCat.ofHom (LinearMap.mulRight A f))

end CategoryTheory.DerivedCategory.PrincipalPower
