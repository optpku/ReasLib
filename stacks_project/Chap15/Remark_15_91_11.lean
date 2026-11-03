/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.BeauvilleLaszlo.ModuleCriterion.Consequences

import StacksCheckRecall

/-!
# Practical module glueability criteria

The completion, Tor, and flatness consequences of the module Beauville-Laszlo criterion are owned
by `ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.BeauvilleLaszlo.ModuleCriterion.Consequences`.

@stack 0BNX
-/

-- The two explicit completion maps used in the first three clauses.

@[stacks 0BNX "completion map on the submodule killed by f"]
#check @fTorsionToAdicCompletion

-- Remark 15.91.11 (1): the completion-tensor injectivity criterion.

-- Remark 15.91.11 (1), sufficient condition: injectivity on the submodule killed by `f`.

-- Remark 15.91.11 (1), intersection criterion: separated `f`-torsion.
@[stacks 0BNX "Remark 15.91.11 (1), intersection criterion"]
#check @fTorsionToAdicCompletion_injective_iff_torsion_inf_principalPowers_eq_bot

-- Remark 15.91.11 (2): first-Tor vanishing after localization.

-- Remark 15.91.11 (2), equivalent condition: localized Tor vanishing as power torsion.

-- Remark 15.91.11 (2), flat special case: flat modules are glueable.

-- Remark 15.91.11 (3): flat extensions make every module glueable.

-- Remark 15.91.11 (3), Noetherian specialization: principal-adic completion.

