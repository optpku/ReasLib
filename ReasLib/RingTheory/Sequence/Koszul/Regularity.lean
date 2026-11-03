/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.RingTheory.Regular.RegularSequence
public import ReasLib.RingTheory.Sequence.Koszul.Family
import Mathlib.Tactic.CrossRefAttribute

/-!
# Koszul regularity

Module-valued and ring-valued regularity predicates expressed through positive homology of finite
Koszul complexes.

@stack 062E
@stack 062F
@stack 0CEM
@stack 062G
@stack 0665
@stack 0668
@stack 068L
@stack 0669
@stack 068M
@stack 066A
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits HomologicalComplex MonoidalCategory ModuleCat

namespace RingTheory.Sequence

variable {R : Type u} [CommRing R]

namespace IsH1RegularOn

end IsH1RegularOn

namespace IsKoszulRegularOn

end IsKoszulRegularOn

namespace IsH1RegularSequence

end IsH1RegularSequence

namespace IsKoszulRegularSequence

end IsKoszulRegularSequence

namespace IsWeaklyRegular

end IsWeaklyRegular

namespace IsRegular

end IsRegular

end RingTheory.Sequence
