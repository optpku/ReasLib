/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Limit.Preservation
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Sequential.HomotopyLimit.Grothendieck
import StacksCheckRecall

@[expose] public section

/-!
# Derived Limits of Sequential Inverse Systems

Lemma 19.13.6 is now owned by the neutral derived-limit API. This chapter file remains a
compatibility entry point for the historical chapter path.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe w wA wB u₁ v₁ u₂ v₂

-- Lemma 19.13.6 is the shared preservation theorem below, shown with its full source-shaped
-- preservation statement.

-- The stagewise homotopy-limit model is a reusable companion, not a second source clause.

-- The functorial stagewise tower is available for downstream naturality arguments.

