/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Henselization
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField
public import Mathlib.Topology.Inseparable

/-!
# Henselizations and specialization of points

This module re-exports scheme henselizations and the residue field algebra
structures induced by morphisms of schemes. It also makes available the
topological relations of specialization and inseparability of points.
-/

open CategoryTheory Opposite
open AlgebraicGeometry

universe u

@[expose] public section

noncomputable section

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme

end
