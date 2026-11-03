/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Sequence.Koszul.Regularity
public import ReasLib.RingTheory.Sequence.QuasiRegular.Basic

/-!
# Regularity Implications for Quasi-Regular Sequences

This leaf contains the reusable implications from regular, Koszul-regular,
and `H1`-regular finite families to the associated-graded formulation of
quasi-regularity.

@stack 0667
-/

@[expose] public section

noncomputable section

universe u v

namespace RingTheory.Sequence

variable {R : Type u} [CommRing R]

namespace IsRegular

end IsRegular

section KoszulRegularity

variable {M : Type u} [AddCommGroup M] [Module R M]

namespace IsH1RegularOn

end IsH1RegularOn

namespace IsKoszulRegularOn

end IsKoszulRegularOn

namespace IsKoszulRegularSequence

end IsKoszulRegularSequence

namespace IsQuasiRegularSequence

end IsQuasiRegularSequence

end KoszulRegularity

end RingTheory.Sequence
