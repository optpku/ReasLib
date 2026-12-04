/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.Henselian
public import ReasLib.AlgebraicGeometry.Scheme.EtaleCohomology.GabberH0

/-!
# Étale global sections, proper morphisms, and henselian rings

This module reexports scheme pullbacks, proper morphisms, and henselian
rings. It also exports the construction that restricts global sections
of a small étale sheaf of sets along a scheme morphism, giving global
sections of the inverse image sheaf.
-/

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom

end
