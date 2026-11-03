/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Category.TopCat.Limits.Basic
public import Mathlib.Topology.Spectral.Basic
public import ReasLib.Topology.Sober.Finite

/-!
# Directed Limits of Finite `T₀` Spaces

This module owns the finite-stage spectrality theorem used for inverse-system
presentations of spectral spaces.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace TopCat

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]

end TopCat
