/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom.Restriction
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Opposite
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Pro.Sequential
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Opposite
public import ReasLib.CategoryTheory.InverseSystem.Sequential
import Mathlib.Tactic.CrossRefAttribute

/-!
# Differential graded modules on inverse systems of algebras

For `A : SequentialInverseSystem (CochainDGAlgebra R)`, this file owns the ordinary category of right differential
graded module systems over `A`.  A transition from stage `n + 1` to stage `n` is expressed over
`A (n + 1)` by restricting the stage-`n` module along `A (n + 1) ⟶ A n`.

This is the global diagram category which is localized when forming `D(ℕ, A)`.  It is distinct
from a category obtained by first localizing the module category at each stage.
-/

@[expose] public section

noncomputable section

universe u x v

open CategoryTheory Opposite

namespace DifferentialGradedModule.InverseSystem

variable {R : Type u} [CommRing R]

namespace System

namespace Hom

end Hom

end System

namespace LeftSystem

end LeftSystem

end DifferentialGradedModule.InverseSystem
