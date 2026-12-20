/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import Mathlib.RingTheory.Localization.Away.Basic
public import ReasLib.RingTheory.LocalRing.Nodal
public import ReasLib.RingTheory.Ideal.AssociatedGraded.DegreeZero

/-!
# Quadratic coordinates for the tangent cone of a node

The map `NodalLocalRing.symmetricQuadraticEvaluation` evaluates the symmetric algebra
of the cotangent space in a chosen basis over the residue field. It sends the first
basis vector to the adjoined root of `a * X^2 + b * X + c` and the second to `1`,
as in dehomogenizing a binary quadratic in the chart where the second coordinate
is nonzero.
-/

@[expose] public section

noncomputable section

open IsLocalRing Polynomial

universe u

namespace NodalLocalRing

variable (A : Type u) [CommRing A] [IsLocalRing A]
variable (e : Module.Basis (Fin 2) (ResidueField A) (CotangentSpace A))

/-- Evaluation of symmetric cotangent tensors in quadratic coordinates. -/
def symmetricQuadraticEvaluation (a b c : ResidueField A) :
    SymmetricAlgebra (ResidueField A) (CotangentSpace A) →ₐ[ResidueField A]
      AdjoinRoot (C a * X ^ 2 + C b * X + C c) :=
  SymmetricAlgebra.lift
    ((e.coord 0).smulRight (AdjoinRoot.root (C a * X ^ 2 + C b * X + C c)) +
      (e.coord 1).smulRight 1)

section Computation

variable (a b c : ResidueField A)
variable (h_relation :
  idealConormalAlgebraQuotient (maximalIdeal A)
      (a • SymmetricAlgebra.ι (ResidueField A) (CotangentSpace A) (e 0) ^ 2 +
        b • (SymmetricAlgebra.ι (ResidueField A) (CotangentSpace A) (e 0) *
          SymmetricAlgebra.ι (ResidueField A) (CotangentSpace A) (e 1)) +
        c • SymmetricAlgebra.ι (ResidueField A) (CotangentSpace A) (e 1) ^ 2) = 0)

variable [IsNodalLocalRing A] (ha : a ≠ 0)

end Computation

end NodalLocalRing
