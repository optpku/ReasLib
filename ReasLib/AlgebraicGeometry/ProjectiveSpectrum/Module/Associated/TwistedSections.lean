/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated.Category
public import ReasLib.Algebra.DirectSum.NatToInt
public import ReasLib.Algebra.Module.Graded.Reindex
public import ReasLib.Algebra.Module.Graded.Decomposition
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.Sections
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.GlobalSections
import Mathlib.Tactic.CrossRefAttribute

/-!
# Associated twisted sections

The integral twists of a module on a projective spectrum assemble into a graded module.  This
file keeps the underlying maps explicit and records their algebraic laws separately.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry DirectSum

noncomputable section

universe u v

namespace AlgebraicGeometry.Proj.TwistedSections

section IntegralBase

variable {R : Type v} {A : Type u} [CommRing R] [CommRing A] [Algebra R A]
variable (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

namespace Integral

end Integral

namespace Integral

end Integral

namespace Integral

end Integral

end IntegralBase

section NonnegativeBase

variable {A : Type u} [CommRing A]
variable (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜]

namespace Nonnegative

section Finite

variable [IsNoetherianRing A]

end Finite

end Nonnegative

end NonnegativeBase

end AlgebraicGeometry.Proj.TwistedSections
