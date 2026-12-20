/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.SymmetricAlgebra.Augmentation
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.LinearAlgebra.TensorAlgebra.Grading

/-!
# Quotient charts for symmetric projective spectra

A split quotient of a module by the base ring determines its symmetric-algebra
standard open.  The chart stores only the quotient and a lift of `1`; all
graded coordinates and fraction maps are derived from those data.
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.Proj

/-- A split quotient of a module onto the base ring. -/
structure SymmetricQuotientChart
    (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M] where
  /-- The linear quotient defining the chart. -/
  quotient : M →ₗ[R] R
  /-- A chosen lift of the unit in the quotient. -/
  generatorLift : M
  /-- The chosen lift maps to the unit. -/
  generatorLift_spec : quotient generatorLift = 1

namespace SymmetricQuotientChart

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]

/-- Construct a symmetric quotient chart from a quotient and a lift of its unit. -/
def ofQuotient (quotient : M →ₗ[R] R) (generatorLift : M)
    (generatorLift_spec : quotient generatorLift = 1) :
    SymmetricQuotientChart R M :=
  ⟨quotient, generatorLift, generatorLift_spec⟩

/-- The canonical grading of the symmetric algebra by powers of its degree-one image. -/
abbrev grading (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M] :
    ℕ → Submodule R (SymmetricAlgebra R M) :=
  (LinearMap.range (SymmetricAlgebra.ι R M : M →ₗ[R] SymmetricAlgebra R M) ^ ·)

/-- The degree-one generator map into the direct sum of the canonical graded pieces. -/
noncomputable def gradedAlgebraGenerator :
    M →ₗ[R] DirectSum ℕ (fun n ↦ ↥(grading R M n)) :=
  DirectSum.lof R ℕ (fun n ↦ ↥(grading R M n)) 1 ∘ₗ
    (SymmetricAlgebra.ι R M).codRestrict _ fun x ↦ by
      simp [grading]

/-- The homogeneous decomposition map of the symmetric algebra. -/
noncomputable def gradedAlgebraDecompose :
    SymmetricAlgebra R M →ₐ[R] DirectSum ℕ (fun n ↦ ↥(grading R M n)) :=
  SymmetricAlgebra.lift gradedAlgebraGenerator

/-- The homogeneous element inverted by the chart. -/
def denominatorAt (_ : SymmetricQuotientChart R M) (s : M) :
    SymmetricAlgebra R M :=
  SymmetricAlgebra.ι R M s

/-- The homogeneous element inverted by the chosen quotient splitting. -/
def denominator (C : SymmetricQuotientChart R M) : SymmetricAlgebra R M :=
  C.denominatorAt C.generatorLift

/-- The degree-zero homogeneous localization for a specified lift of the quotient unit. -/
abbrev awayAt (C : SymmetricQuotientChart R M) (s : M) :=
  HomogeneousLocalization.Away (grading R M) (C.denominatorAt s)

/-- The degree-zero homogeneous localization for the chosen lift. -/
abbrev away (C : SymmetricQuotientChart R M) := C.awayAt C.generatorLift

end SymmetricQuotientChart

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]

/-- The canonical linear map from the quotient kernel to the augmentation cotangent module. -/
def symmetricQuotientKernelToConormal (C : SymmetricQuotientChart R M) :
    LinearMap.ker C.quotient →ₗ[R]
      (SymmetricAlgebra.augmentationIdeal R (LinearMap.ker C.quotient)).Cotangent :=
  SymmetricAlgebra.toAugmentationCotangent R (LinearMap.ker C.quotient)

end AlgebraicGeometry.Proj
