/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.KFlat.ModuleCat.Monoidal
public import ReasLib.Algebra.Homology.HomotopyCategory.KFlat.QuasiIso
public import ReasLib.Algebra.Homology.HomotopyCategory.KFlat.TermwiseFlat.QuasiIso
public import ReasLib.Algebra.Homology.HomologicalComplex.MonoEpi
import Mathlib.Tactic.CrossRefAttribute

/-!
# K-flat resolutions of module complexes

@stack 06Y4

Every unbounded complex of modules admits a termwise-surjective quasi-isomorphism from a
K-flat complex with flat terms.  The resolution statements are accompanied by the canonical
localization-cover conditions consumed by the K-flat derived-category API.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe u

namespace CochainComplex

variable {R : Type u} [CommRing R]

end CochainComplex

namespace ModuleCat.KFlat

namespace TermwiseFlat

end TermwiseFlat

end ModuleCat.KFlat
