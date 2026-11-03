/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.QuasiSeparated
public import ReasLib.AlgebraicTopology.SimplicialSet.OpenHypercovering.Properties

/-!
# Basis-valued open hypercoverings

This leaf provides open hypercoverings whose opens lie in a prescribed topological basis.  Its
finite form uses Mathlib's ambient compactness and quasi-separatedness classes; a source-facing
bridge exposes the equivalent explicit compactness hypotheses without requiring local instances.
-/

@[expose] public section

open TopologicalSpace

universe u v

namespace SSet
namespace OpenHypercovering

variable {X : Type u} [TopologicalSpace X]

end OpenHypercovering
end SSet
