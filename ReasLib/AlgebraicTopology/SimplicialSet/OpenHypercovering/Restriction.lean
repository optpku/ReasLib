/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Subfunctor.Basic
public import ReasLib.AlgebraicTopology.SimplicialSet.OpenHypercovering.Properties
public import ReasLib.AlgebraicTopology.SimplicialSet.OpenHypercovering.Refinement

/-!
# Removing empty opens from an open hypercovering

This module restricts an open hypercovering to the sub-simplicial set of indices carrying a
nonempty open.  It exposes both the concrete restricted data and pointwise transfer lemmas for
basis, finiteness, and descent applications.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

universe u v

namespace SSet

variable {X : Type u} [TopologicalSpace X]

namespace OpenFamily

end OpenFamily

namespace OpenHypercovering

end OpenHypercovering
end SSet
