/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.ClosedSubspace.Basic
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.SupportedQuotient
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Closed immersions from supported quotients

The unconditional closed-embedding, local-surjectivity, and kernel-identification API is owned by
the base `SupportedQuotient` module. This leaf contains only the upgrade that requires local
generation of the quotient kernel and its associated-closed-subspace consequence.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory CategoryTheory.Limits
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.LocallyRingedSpace.SupportedQuotient

end AlgebraicGeometry.LocallyRingedSpace.SupportedQuotient
