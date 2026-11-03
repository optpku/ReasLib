/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta.Int.Derived
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Ideal.Eta.Derived
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Spec
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ideal.Eta.Affine
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction

/-!
# Derived eta for ideal sheaves on schemes

The derived eta functor of an effective Cartier ideal sheaf preserves complexes with
quasicoherent cohomology. On a principal affine scheme, the restricted functor corresponds to
the ring-level derived eta functor under affine derived global sections.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped nonZeroDivisors

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData.Eta.Derived

variable {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.IdealSheafData.Eta.Derived
