/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Submodule.RestrictScalars
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import ReasLib.Algebra.Module.Graded.Shift
public import ReasLib.Algebra.Module.Graded.NatToInt
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated.Functorial
public import ReasLib.Algebra.Module.Graded.TensorProduct.NatInt
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Bilinear
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Topology.Sheaves.Abelian.Sheafification
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Stalk.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk.Sheafification
public import ReasLib.RingTheory.Localization.TensorProduct
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.BasicOpen
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed

/-!
# Twists on weighted polynomial projective spectra

The polynomial rings with weights `(1, 2, 3)` and `(1, 2)` carry canonical weighted gradings
and twisting sheaves on their projective spectra. Over a field, the former has a noninvertible
degree-one twist, while the latter has an invertible degree-one twist whose squared
multiplication to the degree-two twist is not an isomorphism.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory MvPolynomial
open AlgebraicGeometry.Proj.AssociatedModule
open scoped AlgebraicGeometry TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Proj.Weights123

section Constructions

variable (k : Type u) [CommRing k]

/-- The polynomial ring `k[x, y, z]`, with variables indexed by `Fin 3`. -/
abbrev PolynomialRing :=
  MvPolynomial (Fin 3) k

/-- The weight function assigning degrees `1`, `2`, and `3` to `x`, `y`, and `z`. -/
def weight (i : Fin 3) : ℕ :=
  i.val + 1

/-- The weight of a variable is one more than its `Fin 3` index. -/
theorem weight_apply (i : Fin 3) : weight i = i.val + 1 := rfl

/-- The weighted homogeneous grading on `k[x, y, z]`, regarded as an integral submodule family. -/
abbrev grading : ℕ → Submodule ℤ (PolynomialRing k) :=
  fun n ↦ (weightedHomogeneousSubmodule k weight n).restrictScalars ℤ

/-- Membership in `grading k n` is weighted homogeneity of degree `n`. -/
theorem mem_grading_iff (n : ℕ) (f : PolynomialRing k) :
    f ∈ grading k n ↔ IsWeightedHomogeneous weight f n := Iff.rfl

/-- The canonical graded-algebra structure on the restricted weighted polynomial grading. -/
noncomputable instance instGradedAlgebra : GradedAlgebra (grading k) :=
  { (weightedGradedAlgebra k weight) with }

/-- The projective spectrum of the weighted polynomial ring of type `(1, 2, 3)`. -/
abbrev ProjectiveScheme :=
  Proj (grading k)

end Constructions

end AlgebraicGeometry.Proj.Weights123

namespace AlgebraicGeometry.Proj.Weights12

section Constructions

variable (k : Type u) [CommRing k]

/-- The polynomial ring `k[x, y]`, with variables indexed by `Fin 2`. -/
abbrev PolynomialRing :=
  MvPolynomial (Fin 2) k

/-- The weight function assigning degrees `1` and `2` to `x` and `y`. -/
def weight (i : Fin 2) : ℕ :=
  i.val + 1

/-- The weight of a variable is one more than its `Fin 2` index. -/
theorem weight_apply (i : Fin 2) : weight i = i.val + 1 := rfl

/-- The weighted homogeneous grading on `k[x, y]`, regarded as an integral submodule family. -/
abbrev grading : ℕ → Submodule ℤ (PolynomialRing k) :=
  fun n ↦ (weightedHomogeneousSubmodule k weight n).restrictScalars ℤ

/-- Membership in `grading k n` is weighted homogeneity of degree `n`. -/
theorem mem_grading_iff (n : ℕ) (f : PolynomialRing k) :
    f ∈ grading k n ↔ IsWeightedHomogeneous weight f n := Iff.rfl

/-- The canonical graded-algebra structure on the restricted weighted polynomial grading. -/
noncomputable instance instGradedAlgebra : GradedAlgebra (grading k) :=
  { (weightedGradedAlgebra k weight) with }

/-- The projective spectrum of the weighted polynomial ring of type `(1, 2)`. -/
abbrev ProjectiveScheme :=
  Proj (grading k)

/-- The integer-indexed regular grading of the weighted polynomial ring. -/
abbrev integerGrading : ℤ → Submodule ℤ (PolynomialRing k) :=
  DirectSum.Decomposition.natToIntGrading (grading k)

/-- The shift of the regular grading, whose degree-`n` piece is original degree `n + d`. -/
abbrev shifted (d : ℤ) : ℤ → Submodule ℤ (PolynomialRing k) :=
  GradedModule.shiftGrading (integerGrading k) d

end Constructions

end AlgebraicGeometry.Proj.Weights12
