/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom.Restriction.Sequential
public import ReasLib.Algebra.Homology.DifferentialGradedModule.InverseSystem
import Mathlib.Tactic.CrossRefAttribute

/-!
# Transition maps of differential graded module systems

The structure of a DG-module inverse system stores only adjacent transition maps.  This leaf
canonically composes them to produce the map over every inequality of indices, together with
the identity, composition, and naturality API used by derived evaluation and pro-objects.
-/

@[expose] public section

noncomputable section

universe u x v

open CategoryTheory Opposite

namespace DifferentialGradedModule.InverseSystem.System

variable {R : Type u} [CommRing R]

end DifferentialGradedModule.InverseSystem.System
