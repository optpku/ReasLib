/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.Regular
public import ReasLib.Algebra.Homology.CochainDGAlgebra.HomologyZero
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The ordinary endomorphism algebra of the regular derived object

The graded self-extension comparison is most useful downstream after its degree-zero part has
been exposed as an ordinary algebra map.  This leaf owns that transport and keeps the chosen
zero-shift comparison out of Morita statements.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open DifferentialGradedCategory
open scoped DifferentialGradedCategory

universe u v

namespace DifferentialGradedModule.Derived

variable {R : Type u} [CommRing R]

end DifferentialGradedModule.Derived
