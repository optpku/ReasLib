/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.KFlat
public import ReasLib.Algebra.Homology.DifferentialGradedModule.BaseChange.Derived.Right
public import ReasLib.Algebra.Homology.DifferentialGradedModule.KFlat
public import Mathlib.Tactic.CrossRefAttribute

/-!
# K-Flat Base Change Comparisons

K-flatness identifies the left- and right-derived models of ordinary base change and makes the
ordinary tensor representative compute relative derived tensor.  The DGA carrier universes for
`A` and `S` are independent; the same-universe restriction belongs only to the restriction-square
model.
-/

@[expose] public section

noncomputable section

universe uR uS uA

open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace DifferentialGradedModule.BaseChange

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S] [Algebra R S]

end DifferentialGradedModule.BaseChange
