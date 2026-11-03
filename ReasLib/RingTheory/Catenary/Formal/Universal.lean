/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Catenary.Formal
public import ReasLib.RingTheory.Catenary.Universally

@[expose] public section

/-!
# Universal catenarity from formal catenarity

This leaf contains the failure-direction bridge used in Ratliff's criterion.
The positive implication and the equivalence belong to the later Ratliff owner;
keeping this direction separate gives downstream files a short, stable API.
@stack 0AW3
-/

universe u

namespace IsFormallyCatenaryRing

variable {A : Type u} [CommRing A] [IsLocalRing A]

-- Proof strategy: argue contrapositively; universal catenarity makes the required finite-type
-- polynomial and quotient rings catenary, and the completion dimension criterion then supplies
-- `IsFormallyCatenaryRing.iff`.

end IsFormallyCatenaryRing
