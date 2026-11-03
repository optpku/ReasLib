/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.InverseSystem.EventualZero
public import ReasLib.RingTheory.Sequence.Koszul.Power
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Tactic.CrossRefAttribute

/-!
# Weakly proregular finite families

Weak proregularity is expressed on the canonical powered Koszul chain tower. Since these are
chain complexes, the source's negative cohomological degrees correspond to positive homological
degrees here.
-/

@[expose] public section

noncomputable section

open CategoryTheory ComplexShape

universe u v

namespace KoszulComplex

variable {R : Type u} [CommRing R]

namespace IsWeaklyProregular

end IsWeaklyProregular

end KoszulComplex
