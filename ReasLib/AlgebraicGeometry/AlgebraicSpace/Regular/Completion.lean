/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.BaseChange.Completion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.HenselianLocalRing.Completion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Regular
public import ReasLib.AlgebraicGeometry.Scheme.Regular.Completion

/-!
# Regularity of algebraic spaces after base change to completion

Regularity of henselian local rings descends along base change to the
maximal-ideal completion of a Noetherian local ring, and is equivalent on the
closed fibre. For proper decent algebraic spaces, global regularity is equivalent
before and after this base change.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry IsLocalRing

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace


namespace completionBaseChange

end completionBaseChange

end AlgebraicGeometry.AlgebraicSpace
