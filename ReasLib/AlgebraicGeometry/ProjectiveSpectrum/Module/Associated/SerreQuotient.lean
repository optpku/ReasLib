/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Graded.Left.Torsion
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated.Functorial
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent
import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre
public import ReasLib.Algebra.DirectSum.NatToInt
public import ReasLib.Algebra.Module.Graded.Reindex
public import ReasLib.Algebra.Module.Graded.Decomposition
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.Sections
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.GlobalSections
public import ReasLib.CategoryTheory.Abelian.SerreQuotient
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Basic
public import ReasLib.RingTheory.GradedAlgebra.PositiveGenerators
public import Mathlib.RingTheory.FiniteType
import Mathlib.Tactic.CrossRefAttribute

/-!
# Serre quotients of finite graded modules

The two canonical Serre quotients are formed from the kernel of associated sheafification and,
under degree-one generation, from eventual high-degree torsion.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Proj.Associated

variable {A : Type u} [CommRing A]
variable (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜]

/-- A graded module is irrelevant for a positive generating family when its pieces in the
positive-generator period eventually vanish. -/
def IsIrrelevantFor (G : GradedAlgebra.PositiveGenerators 𝒜)
    (M : GradedModule.Left 𝒜 ℤ) : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, M.grading ((n * G.period : ℕ) : ℤ) = ⊥

namespace Irrelevant

end Irrelevant

namespace Torsion

end Torsion

end AlgebraicGeometry.Proj.Associated
