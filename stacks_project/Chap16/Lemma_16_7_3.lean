/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.RingTheory.Smooth.Resolution.PrincipalAnnihilator.PowerLift

@[expose] public section

/- Lemma 16.7.3 constructs the eighth-power specialization of the reusable
principal-power lift from the source-facing pair of reduction maps. -/

#check @AlgHom.Factorisation.Through
#check @AlgHom.Factorisation.Through.ofMaps
#check @AlgHom.Factorisation.Finite.PrincipalPowerLift

#check @Algebra.PrincipalQuotient.mk

#check @RingHom.singularIdealIn
#check @Localization.awayMap
#check @Module.IsTorsionStable
