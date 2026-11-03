/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.CategoryTheory.Functor.OfSequence
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.InverseSystem.Localization
public import ReasLib.Algebra.Homology.DifferentialGradedModule.TensorProduct.Restriction
public import ReasLib.CategoryTheory.InverseSystem.Sequential
public import ReasLib.CategoryTheory.Functor.Derived.DefinedAt.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative derived tensor towers over inverse systems of DGAs

Fixing a left DG-module system `N` over `A`, ordinary relative tensor and its restriction
comparison produce a sequential inverse system in `D(R)` from every right DG-module system.
The total left-derived functor of this construction is the canonical tensor-tower functor out of
the global localization `D(ℕ, A)`.
-/

@[expose] public section

noncomputable section

universe u x v w

open CategoryTheory Opposite

namespace DifferentialGradedModule.InverseSystem.TensorProduct.FixedLeft

variable {R : Type u} [CommRing R]

end DifferentialGradedModule.InverseSystem.TensorProduct.FixedLeft
