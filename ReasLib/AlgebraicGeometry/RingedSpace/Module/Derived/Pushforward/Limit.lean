/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pushforward.Limit
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward
import Mathlib.Tactic.CrossRefAttribute

/-!
# Sequential derived limits and pushforward on ringed spaces

This file exposes the ringed-space specialization of the generic ringed-site preservation theorem.
The additive, Grothendieck, countable-product, and `AB4*` hypotheses are canonical instances and do
not appear as ambient parameters in the public interface.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.moduleDerivedPushforward

end AlgebraicGeometry.RingedSpace.moduleDerivedPushforward

end
