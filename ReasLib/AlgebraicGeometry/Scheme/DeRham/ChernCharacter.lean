/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.RationalCohomology
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.FirstChern
public import ReasLib.AlgebraicGeometry.Scheme.K0.VectorBundle.Pullback
public import ReasLib.AlgebraicGeometry.ChernClass.ChernCharacter
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Quasi-compact quasi-separated schemes for rational de Rham theory

`QcqsScheme` is the full subcategory of schemes over the rationals whose underlying
spaces are quasi-compact and quasi-separated. The module brings this category
together with rational de Rham cohomology, first Chern classes, pullback in
vector-bundle `K₀`, and the general Chern character theory.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham.Rational

/-- The full subcategory of schemes over `ℚ` whose underlying spaces are quasi-compact
and quasi-separated. -/
abbrev QcqsScheme :=
  ObjectProperty.FullSubcategory (fun X : SchemeOverField (ULift.{u} ℚ) ↦
    CompactSpace X.left ∧ QuasiSeparatedSpace X.left)

end AlgebraicGeometry.Scheme.DeRham.Rational
