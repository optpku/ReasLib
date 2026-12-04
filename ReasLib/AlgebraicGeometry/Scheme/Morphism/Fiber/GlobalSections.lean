/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.Topology.Sheaves.Stalks
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections

/-!
# Scheme fibers, stalks, and global sections

This module brings together scheme fibers over residue fields, stalks of
sheaves, and rings of global functions. For a scheme over an affine base,
the global-sections import supplies the algebra over the base ring induced
by the structure morphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.FiberSections

variable {X S : Scheme.{u}}

end AlgebraicGeometry.Scheme.Hom.FiberSections

end
