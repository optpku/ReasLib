/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Module.PUnit
public import Mathlib.Algebra.Module.ULift
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.CategoryTheory.IsomorphismClasses
public import ReasLib.AlgebraicGeometry.PuncturedAffineSpace
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Underlying

/-!
# Cohomology of finite-dimensional punctured affine space

The structure sheaf on affine space punctured at the origin has explicit
degree-zero and positive-degree cohomology models.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.PuncturedAffineSpace

/-- The structure morphism from affine `d`-space punctured at the origin to the field `k`. -/
abbrev puncturedToBase (d : ℕ) (k : Type u) [Field k] :
    (puncturedOpen (ULift.{u} (Fin d)) k).toScheme ⟶ Spec (CommRingCat.of k) :=
  (puncturedOpen (ULift.{u} (Fin d)) k).ι ≫ toBase (ULift.{u} (Fin d)) k

/-- The structure sheaf on punctured affine `d`-space, regarded as a sheaf of modules. -/
abbrev unitModule (d : ℕ) (k : Type u) [Field k] :
    (puncturedOpen (ULift.{u} (Fin d)) k).toScheme.Modules :=
  SheafOfModules.unit (puncturedOpen (ULift.{u} (Fin d)) k).toScheme.ringCatSheaf

/-- Degree-zero sections are zero in dimension zero, Laurent polynomials in dimension one,
and the polynomial coordinate ring in dimensions at least two. -/
def sectionsModel (d : ℕ) (k : Type u) [Field k] : Type u :=
  match d with
  | 0 => ULift.{u} PUnit
  | 1 => LaurentPolynomial k
  | n + 2 => coordinateRing (ULift.{u} (Fin (n + 2))) k

/-- The additive group structure on the degree-zero sections model. -/
instance instAddCommGroupSectionsModel (d : ℕ) (k : Type u) [Field k] :
    AddCommGroup (sectionsModel d k) :=
  match d with
  | 0 => inferInstanceAs (AddCommGroup (ULift.{u} PUnit))
  | 1 => inferInstanceAs (AddCommGroup (LaurentPolynomial k))
  | n + 2 => inferInstanceAs (AddCommGroup (coordinateRing (ULift.{u} (Fin (n + 2))) k))

/-- The scalar action of `k` on the degree-zero sections model. -/
instance instModuleSectionsModel (d : ℕ) (k : Type u) [Field k] :
    Module k (sectionsModel d k) :=
  match d with
  | 0 => inferInstanceAs (Module k (ULift.{u} PUnit))
  | 1 => inferInstanceAs (Module k (LaurentPolynomial k))
  | n + 2 => inferInstanceAs (Module k (coordinateRing (ULift.{u} (Fin (n + 2))) k))

/-- Exponent vectors strictly negative in every coordinate. -/
abbrev negativeExponent (d : ℕ) :=
  {a : Fin d → ℤ // ∀ i, a i < 0}

/-- Finitely supported `k`-linear combinations of strictly negative Laurent monomials. -/
abbrev negativeLaurent (d : ℕ) (k : Type u) [Field k] :=
  negativeExponent d →₀ k

end AlgebraicGeometry.PuncturedAffineSpace
