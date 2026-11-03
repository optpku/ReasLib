/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.KrullDimension.Basic
public import ReasLib.RingTheory.Normal.Nagata
public import ReasLib.RingTheory.Regular.JRing
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# One-Dimensional J-2 Rings

@stack 07PJ

The reusable statements use mathlib's `Ring.KrullDimLE 1` owner. The equality-based companions
retain the textbook formulation without installing a dimension equality as an instance.
-/

universe u v

namespace IsJ2Ring

end IsJ2Ring
