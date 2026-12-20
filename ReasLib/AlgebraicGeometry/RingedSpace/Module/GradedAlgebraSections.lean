/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.DirectSum.Ring
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Commutative

/-!
# Graded global sections of an algebra sheaf

The nonnegative homogeneous global sections of an integer-graded algebra sheaf form an
externally graded ring. Its internal homogeneous summands give the grading used by projective
constructions.
-/

@[expose] public section

open CategoryTheory Opposite
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.GradedAlgebraSections

variable {X : RingedSpace.{u}}
variable (𝒜 : GradedAlgebraSheaf.{u, u} X.sheaf)

/-- The global sections of the nonnegative homogeneous piece of degree `n`. -/
abbrev degree (n : ℕ) : Type u :=
  ↥((𝒜.obj (n : ℤ)).val.obj (op ⊤))

/-- The external direct sum of the nonnegative homogeneous global sections. -/
abbrev ring : Type u :=
  ⨁ n : ℕ, degree 𝒜 n

/-- The unit section in degree zero. -/
instance instGOne : GradedMonoid.GOne (degree 𝒜) where
  one := 𝒜.one (op ⊤)

end AlgebraicGeometry.RingedSpace.GradedAlgebraSections
