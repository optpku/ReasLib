/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.DifferentialGraded
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra

/-!
# Endomorphism DG Algebras

The graded homs of a differential graded category form cochain complexes.  Specializing both
objects to `x` gives the canonical endomorphism differential graded algebra of `x`.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory

namespace DifferentialGradedCategory

variable {R : Type u} [CommRing R]
variable {C : Type v} [D : DifferentialGradedCategory.{u, v, w} R C]

open scoped DifferentialGradedCategory

/-- The degree-`n` hom component from `x` to `y` in a differential graded category. -/
@[stacks 09LE "hom component in a differential graded category"]
abbrev homComponent (x y : C) (n : ℤ) : ModuleCat.{w} R :=
  ModuleCat.of R (x ⟶[n] y)

/-- The value of homogeneous multiplication in the endomorphism DGA. -/
@[stacks 09LE "homogeneous endomorphism multiplication"]
def endomorphismMulValue (x : C) (n m : ℤ)
    (a : homComponent x x n) (b : homComponent x x m) : homComponent x x (n + m) :=
  @castHom ℤ (fun k : ℤ ↦ x ⟶[k] x) (m + n) (n + m)
    (Int.add_comm m n) (D.comp a b)

end DifferentialGradedCategory
