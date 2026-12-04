/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Depth.Localization
public import ReasLib.RingTheory.Normal.Local
public import ReasLib.RingTheory.Completion.LocalRing

/-!
# Depth, normality, and completion in local algebra

This module re-exports the modules for depth and localization, normal local
rings, and complete local rings. Here completeness is adic completeness with
respect to the maximal ideal.
-/

@[expose] public section

open scoped ENat

universe u

namespace IsNormalRing

end IsNormalRing
