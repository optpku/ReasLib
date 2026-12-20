/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Module.Graded.Bimodule.Category
public import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Tactic.CrossRefAttribute

/-!
# Shifts of graded modules and bimodules

The grading shift is constructed for right modules over any additively graded algebra. For a
left module over an integer-graded algebra, the shift additionally pulls the action back along
the Koszul sign automorphism. These two constructions induce the corresponding shifts of graded
bimodules.
-/

@[expose] public section

noncomputable section

universe x y w v u

open scoped DirectSum
open CategoryTheory

namespace GradedModule

section Grading

variable {ι : Type x} [AddGroup ι]
variable {R : Type u} [Semiring R]
variable {M : Type y} [AddCommMonoid M] [Module R M]

/-- Reindex an internal grading by translation, so that shifted degree `n` is original degree
`n + k`. -/
def shiftGrading (𝓜 : ι → Submodule R M) (k : ι) : ι → Submodule R M :=
  fun n ↦ 𝓜 ((Equiv.addRight (-k)).symm n)

variable [DecidableEq ι]

/-- The decomposition map for a translated grading, obtained by reindexing the original direct
sum decomposition. -/
def shiftDecompose (𝓜 : ι → Submodule R M) [DirectSum.Decomposition 𝓜] (k : ι) :
    M →ₗ[R] (⨁ n : ι, shiftGrading 𝓜 k n) :=
  (DirectSum.lequivCongrLeft R (Equiv.addRight (-k))).toLinearMap.comp
    (DirectSum.decomposeLinearEquiv 𝓜).toLinearMap

end Grading

namespace Right

variable {ι : Type x} [DecidableEq ι] [AddCommGroup ι]
variable {R : Type u} [CommRing R]
variable {A : Type v} [Ring A] [Algebra R A]
variable {𝒜 : ι → Submodule R A} [GradedAlgebra 𝒜]

end Right

end GradedModule

namespace GradedAlgebra

variable {R : Type u} [CommRing R]
variable {A : Type v} [Ring A] [Algebra R A]

end GradedAlgebra

namespace GradedModule

namespace Left

variable {R : Type u} [CommRing R]
variable {A : Type v} [Ring A] [Algebra R A]
variable {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]

end Left

namespace Bimodule

variable {ι : Type x} [DecidableEq ι] [AddCommGroup ι]
variable {R : Type u} [CommRing R]
variable {A : Type v} [Ring A] [Algebra R A]
variable {B : Type w} [Ring B] [Algebra R B]
variable {𝒜 : ι → Submodule R A} [GradedAlgebra 𝒜]
variable {𝒝 : ι → Submodule R B} [GradedAlgebra 𝒝]

end Bimodule

namespace Bimodule

variable {R : Type u} [CommRing R]
variable {A : Type v} [Ring A] [Algebra R A]
variable {B : Type w} [Ring B] [Algebra R B]
variable {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
variable {𝒝 : ℤ → Submodule R B} [GradedAlgebra 𝒝]

end Bimodule

end GradedModule
