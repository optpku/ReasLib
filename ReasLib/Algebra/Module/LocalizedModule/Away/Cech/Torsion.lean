/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Module.Torsion.Basic
public import ReasLib.Algebra.Module.LocalizedModule.Away.Cech
public import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 0565
# Torsion detected by principal-open localization families

The principal-open Cech family map detects elements annihilated by powers of
the chosen denominators.  For a finite family, its injectivity is equivalent
to vanishing of the submodule annihilated by every denominator.  This leaf
also names the coordinatewise scalar-multiplication map used in that finite
reduction.
-/

@[expose] public section

universe u v w

namespace LocalizedModule.Away.Cech

variable {R : Type u} {ι : Type w}

/-- The coordinatewise scalar-multiplication map associated to a family of
elements of a commutative semiring. -/
@[stacks 0565 "scalar-multiplication family map"]
def smulFamilyMap [CommSemiring R] (M : Type v) [AddCommMonoid M] [Module R M]
    (f : ι → R) : M →ₗ[R] (ι → M) :=
  LinearMap.pi fun i ↦ DistribSMul.toLinearMap R M (f i)

end LocalizedModule.Away.Cech
