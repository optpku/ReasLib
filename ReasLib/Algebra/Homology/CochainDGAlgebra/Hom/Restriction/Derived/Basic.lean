/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom.Restriction
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived Restriction of Scalars

Restriction of scalars preserves quasi-isomorphisms, hence descends canonically through the
Verdier localizations of differential graded modules.  This leaf owns only that localization
lift and its factorization.
-/

@[expose] public section

noncomputable section

universe u v w x

open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace CochainDGAlgebra.Hom

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R} {B : CochainDGAlgebra.{u, w} R}

namespace Derived

end Derived

variable (f : Hom A B)

end CochainDGAlgebra.Hom
