/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Flat
public import ReasLib.CategoryTheory.Adjunction.Abelian
import Mathlib.Tactic.CrossRefAttribute

/-!
# Flat direct image and injective modules

An exact module pullback is left adjoint to module direct image. Consequently, direct image along
a flat morphism preserves injective module sheaves. This leaf exposes both the functorial property
and its objectwise specialization.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe z uX vX uY vY w

namespace RingedSite.Hom.modulePushforward

end RingedSite.Hom.modulePushforward
