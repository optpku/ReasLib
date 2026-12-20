/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Catenary.Universally
public import ReasLib.RingTheory.Regular.GRing
public import ReasLib.RingTheory.Regular.JRing

@[expose] public section

/-!
# Excellent rings

Quasi-excellence and excellence are component owners.  Explicit component constructors avoid
installing temporary instances merely to assemble these propositions.

@stack 07QT
-/

universe u v

variable (R : Type u) [CommRing R]

/-- A ring is quasi-excellent when it is a `G`-ring and `J-2`. -/
@[stacks 07QT "(1), quasi-excellent rings"]
class IsQuasiExcellentRing : Prop extends IsGRing R, IsJ2Ring.{u, v} R

/-- A ring is excellent when it is quasi-excellent and universally catenary. -/
@[stacks 07QT "(2), excellent rings"]
class IsExcellentRing : Prop extends IsQuasiExcellentRing.{u, v} R,
    UniversallyCatenaryRing.{u, v} R

namespace IsQuasiExcellentRing

end IsQuasiExcellentRing

namespace IsExcellentRing

end IsExcellentRing

