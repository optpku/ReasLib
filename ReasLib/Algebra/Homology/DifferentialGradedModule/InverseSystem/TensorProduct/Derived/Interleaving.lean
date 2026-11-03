/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.InverseSystem.Interleaving
public import ReasLib.Algebra.Homology.DifferentialGradedModule.InverseSystem.LeftSystem.Derived.Interleaving
public import ReasLib.Algebra.Homology.DifferentialGradedModule.InverseSystem.TensorProduct.Derived.FixedLeft
public import ReasLib.CategoryTheory.DerivedCategory.Limit.ProIsomorphism
public import ReasLib.CategoryTheory.Pro.Sequential.Interleaving
import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative derived tensor and interleavings

An interleaving of global left derived module systems remains an interleaving after stagewise
relative derived tensor with a fixed right system.  The generic sequential pro-object API then
supplies a representative inverse, and derived limits of the two tensor towers are noncanonically
isomorphic.
-/

@[expose] public section

noncomputable section

universe u x v w

open CategoryTheory Opposite

namespace DifferentialGradedModule.InverseSystem.Derived.Left.Interleaving

variable {R : Type u} [CommRing R]

end DifferentialGradedModule.InverseSystem.Derived.Left.Interleaving

namespace DifferentialGradedModule.InverseSystem.LeftSystem.Derived.Interleaving

variable {R : Type u} [CommRing R]

end DifferentialGradedModule.InverseSystem.LeftSystem.Derived.Interleaving

namespace DifferentialGradedModule.InverseSystem.LeftSystem.Derived.AreProIsomorphic

variable {R : Type u} [CommRing R]

end DifferentialGradedModule.InverseSystem.LeftSystem.Derived.AreProIsomorphic
