/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Canonical
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.Comparison

/-!
# Subcanonical topologies on schemes

This module re-exports the canonical topology, the finest Grothendieck topology
for which all representable presheaves are sheaves. It also re-exports the
comparisons for the fppf topology on schemes, including its inclusion in the
fpqc topology and the resulting subcanonicality of the fppf topology.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.StandardTopology

end AlgebraicGeometry.StandardTopology
