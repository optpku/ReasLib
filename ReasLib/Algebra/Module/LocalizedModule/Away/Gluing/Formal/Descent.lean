/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.Formal.Equivalence
public import ReasLib.Algebra.Category.ModuleCat.IdealPower.BaseChange
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Additive
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
import Mathlib.Tactic.CrossRefAttribute

/-!
# Descent of module maps through formal gluing

Under the formal-gluing hypotheses, a map with ideal-power-torsion kernel
and cokernel descends across extension of scalars.  The two possible
orientations are kept separate.  Once a descended map and its comparison
isomorphism are fixed, the kernel and cokernel comparisons are canonical:
they come from preservation of kernels by flat base change, preservation of
cokernels by extension of scalars, and transport across the comparison
square.

@stack 0ALK
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

universe u

noncomputable section

namespace LocalizedModule.Away.FormalGluing

variable {R S : Type u} [CommRing R] [CommRing S]

end LocalizedModule.Away.FormalGluing
