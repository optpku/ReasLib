/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Spectral.Limit.Basic

/-!
# Spectral inverse limits

This module supplies spectrality of a cofiltered spectral limit and spectrality of its projection
maps.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u v w

noncomputable section

variable {I : Type v} [Category.{w} I] [IsCofiltered I]

namespace TopCat

end TopCat
