/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Completion.ProperSupport
import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Completion.Proper
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules

noncomputable section

universe u

/- Remark 30.27.2 (Unwinding Grothendieck's existence theorem): coherent formal modules encode
the pushed-forward coherent modules on the infinitesimal thickenings through annihilation by powers
of `I` and successor quotient compatibility, with the first stage carrying the support condition.
The special proper case omits that support restriction. -/

