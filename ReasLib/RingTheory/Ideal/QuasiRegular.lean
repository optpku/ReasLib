/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Ideal.Regularity
public import ReasLib.RingTheory.Sequence.QuasiRegular.Regularity

/-!
# Zariski-Local Quasi-Regular Ideals

@stack 07CV
@stack 07CW

This leaf owns the local ideal predicate defined by quasi-regular generating
families on principal opens, together with its position in the regularity
hierarchy.
-/

@[expose] public section

universe u

open RingTheory.Sequence

namespace Ideal

variable {R : Type u} [CommRing R]

namespace IsQuasiRegularIdeal

end IsQuasiRegularIdeal

namespace IsH1RegularIdeal

end IsH1RegularIdeal

namespace IsKoszulRegularIdeal

end IsKoszulRegularIdeal

end Ideal
