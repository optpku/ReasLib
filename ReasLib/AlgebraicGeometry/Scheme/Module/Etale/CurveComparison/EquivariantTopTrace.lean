/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-!
# The top cohomology map into a lower truncation

For an integer-indexed cochain complex in an abelian category, the cohomology
in degree `n` maps canonically to the degree-`n` term of the truncation in
degrees at least `n`. The map is the inclusion of cohomology into opcycles
followed by the identification of opcycles with that term of the truncation.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits
noncomputable section
universe w v u

namespace ActualEquivariantTopTrace
variable {A : Type u} [Category.{v} A] [Abelian A]
variable (K : CochainComplex A ℤ) (n : ℤ)

/-- The canonical top homology class enters the lower truncation through
homology -> opcycles. This is an actual map in the ambient category A. -/
def topComponent : K.homology n ⟶ (K.truncGE n).X n :=
  K.homologyι n ≫ (K.truncGEXIsoOpcycles n).inv

variable [HasDerivedCategory.{w} A]

end ActualEquivariantTopTrace
