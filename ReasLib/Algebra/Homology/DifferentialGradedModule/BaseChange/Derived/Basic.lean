/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.BaseChange
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Derived
public import ReasLib.CategoryTheory.Functor.Derived.Transformation
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Left-Derived Base Change of Differential Graded Modules

Ordinary ground-ring base change is derived on the canonical DG derived categories and
compared with relative derived tensor extension.  This foundational leaf has no K-flatness,
right-derived, restriction, or degree-zero dependencies.  The DGA carrier universes for `A` and
`S` are independent; the ordinary base-change module and derived-category carrier is
`max uA uS`.
-/

@[expose] public section

noncomputable section

universe uR uS uA

open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace DifferentialGradedModule.BaseChange

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S] [Algebra R S]

end DifferentialGradedModule.BaseChange
