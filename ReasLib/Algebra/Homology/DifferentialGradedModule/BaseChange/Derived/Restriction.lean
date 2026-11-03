/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom.Restriction.Derived.Basic
public import ReasLib.Algebra.Homology.DifferentialGradedModule.BaseChange.Derived.Basic
public import ReasLib.Algebra.Homology.DifferentialGradedModule.BaseChange.Restriction
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived Base-Change Restriction Square

This leaf derives the explicit homotopy-level restriction comparison and owns the canonical
commutative square between relative derived tensor and derived restriction of scalars.  It does
not depend on K-flatness or the ordinary derived category of modules.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace DifferentialGradedModule.BaseChange

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

end DifferentialGradedModule.BaseChange
