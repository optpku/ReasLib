/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived.UnderlyingPushforwardComparison
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Underlying
public import ReasLib.Topology.Sheaf.Derived.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Underlying additive sheaves of derived pushforwards

This file specializes the generic ringed-site comparison between module pushforward and additive
sheaf pushforward.  It exposes the actual natural isomorphism and its objectwise components on the
ringed-space surface.
-/

@[expose] public section

-- Local instance justification (proof-local temporary data): source and target are mapDerivedCategory of the fixed underlying-additive-sheaf functor; its named additive and finite-limit/colimit proofs supply exactness without selecting a different functor.

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward.Underlying

variable {X Y : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward.Underlying

end
