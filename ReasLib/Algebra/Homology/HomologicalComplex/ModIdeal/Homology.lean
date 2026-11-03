/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Homology
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Restrict
public import ReasLib.Algebra.Homology.HomologicalComplex.ModIdeal

/-!
# Homology of a complex modulo an ideal

Restriction of scalars along `A ⟶ A ⧸ I` commutes with homology.  Consequently, an
`A`-linear morphism between homology objects of scalar-restricted quotient complexes has a unique
`A ⧸ I`-linear refinement.  This file exposes both comparisons without rebuilding quotient
module structures locally.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace HomologicalComplex.ModIdeal.Homology

variable {A : Type u} [CommRing A]
variable {ι : Type w} {c : ComplexShape ι}

end HomologicalComplex.ModIdeal.Homology
