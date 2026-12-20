/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.Over.StalkGluing
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite-presentation gluing over a finite family of stalks

This module packages the product categories, restriction functors, and categorical pullback used
to compare finite-presentation schemes with gluing data over finitely many local schemes.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.ObjectProperty
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

/-- The product of the finite-presentation categories over the intersections of a family of stalk
schemes with an open subscheme. -/
abbrev finitePresentationStalkOpenProduct
    {ι : Type u} (S : Scheme.{u}) (U : S.Opens) (s : ι → S) : Type (u + 1) :=
  (i : ι) → FinitePresentationOver (stalkOpenIntersection S U (s i)).toScheme

/-- The product of the finite-presentation categories over a family of local schemes. -/
abbrev finitePresentationStalkProduct
    {ι : Type u} (S : Scheme.{u}) (s : ι → S) : Type (u + 1) :=
  (i : ι) → FinitePresentationOver (Spec (S.presheaf.stalk (s i)))

end AlgebraicGeometry
