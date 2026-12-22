/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Mathlib.LinearAlgebra.TensorAlgebra.Grading
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Basic
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.BasicOpen
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TopSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Tilde.PullbackSections
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import ReasLib.CategoryTheory.Monoidal.InvertibleQuotient.IsoClass
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import ReasLib.CategoryTheory.Limits.Shapes.Pullback.Graph
public import ReasLib.Algebra.Category.ModuleCat.SymmetricPower.DegreeOne
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SymmetricPower
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Commutative
public import ReasLib.Algebra.Category.ModuleCat.SymmetricPower.Multiplication
public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveBundle.Lift
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.DegreeOneQuotient

/-!
# Projective schemes of vector spaces

For a vector space `V` over a field `k`, this file constructs the projective scheme
`Proj(SymmetricAlgebra k V)`, its structure morphism, its comparison with standard projective
space after choosing a basis, and its functorial description by invertible quotients.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace.VectorSpace

variable {k : Type u} [Field k]
variable {V : Type u} [AddCommGroup V] [Module k V]

/-- The module sheaf on `Spec(k)` associated to a `k`-vector space. -/
noncomputable abbrev moduleSheaf
    (k : Type u) [Field k] (V : Type u) [AddCommGroup V] [Module k V] :
    (Spec (CommRingCat.of k)).Modules :=
  (tilde (ModuleCat.of (CommRingCat.of k) V) :
    (Spec (CommRingCat.of k)).Modules)

/-- The global section of the affine module sheaf associated to a vector. -/
noncomputable abbrev moduleSection (v : V) : (moduleSheaf k V).sections :=
  RingedSpace.sectionFromTop (moduleSheaf k V)
    ((tilde.isoTop (ModuleCat.of (CommRingCat.of k) V)).hom v)

/-- The section associated to a vector is obtained through the affine tilde comparison. -/
theorem moduleSection_def (v : V) :
    moduleSection v =
      RingedSpace.sectionFromTop (moduleSheaf k V)
        ((tilde.isoTop (ModuleCat.of (CommRingCat.of k) V)).hom v) :=
  rfl

/-- The grading of the symmetric algebra by powers of its degree-one image. -/
abbrev grading
    (k : Type u) [Field k] (V : Type u) [AddCommGroup V] [Module k V] :
    ℕ → Submodule k (SymmetricAlgebra k V) :=
  (LinearMap.range (SymmetricAlgebra.ι k V : V →ₗ[k] SymmetricAlgebra k V) ^ ·)

/-- The degree-one generator map for the direct-sum decomposition of the symmetric algebra. -/
noncomputable def gradedAlgebraGenerator :
    V →ₗ[k] DirectSum ℕ (fun i ↦ ↥(grading k V i)) :=
  DirectSum.lof k ℕ (fun i ↦ ↥(grading k V i)) 1 ∘ₗ
    (SymmetricAlgebra.ι k V).codRestrict _ fun v ↦ by
      simpa [grading] using LinearMap.mem_range_self (SymmetricAlgebra.ι k V) v

/-- The explicit homogeneous decomposition map for the symmetric algebra. -/
noncomputable def gradedAlgebraDecompose :
    SymmetricAlgebra k V →ₐ[k] DirectSum ℕ (fun i ↦ ↥(grading k V i)) :=
  SymmetricAlgebra.lift gradedAlgebraGenerator

end AlgebraicGeometry.ProjectiveSpace.VectorSpace
