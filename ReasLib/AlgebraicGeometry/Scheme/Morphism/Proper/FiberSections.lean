/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.GlobalSections

/-!
# Proper morphisms and fiber sections

This module brings together the theory of proper morphisms of schemes and the
interface for scheme fibers, stalks, and global sections. In particular, the
imports provide fibers over residue fields and the base-ring algebra structure
on global sections for schemes over an affine base.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry.Scheme.Hom.FiberSections
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.IsProper

end AlgebraicGeometry.IsProper

end
