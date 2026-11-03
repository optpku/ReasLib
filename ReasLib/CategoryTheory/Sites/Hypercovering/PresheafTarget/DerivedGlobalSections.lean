/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import ReasLib.Algebra.Homology.DerivedCategory.AddCommGrpCat
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Cochain
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Homotopy.Naturality
public import ReasLib.CategoryTheory.Functor.Derived.Composition.Right
public import ReasLib.CategoryTheory.Sites.GlobalSections.Additive
public import ReasLib.CategoryTheory.Sites.ConstantSheaf.Restriction
public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.DerivedDescent

/-!
# Derived global-sections comparison for a hypercovering

If `K` is a hypercovering of the terminal presheaf, global sections on the total
site identify with global sections after `a_*`, and this identification transports
to unbounded derived global sections. The canonical comparison
`RΓ(C, -) ⟶ a⁻¹ ⋙ RΓ((C / K)_total, -)` is the derived unit of `a⁻¹ ⊣ Ra_*`
followed by that Leray identification.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite Functor ComplexShape
open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe w v u

namespace CategoryTheory.SemiRepresentableFamily

variable {C : Type u} [Category.{v} C]
variable (J : GrothendieckTopology C)
variable [h_eq : HasEqualizers C] [h_pb : HasPullbacks C]
include h_eq h_pb

variable [HasSheafify J AddCommGrpCat.{max w u v}]

variable [HasGlobalSectionsFunctor J AddCommGrpCat.{max w u v}]

end CategoryTheory.SemiRepresentableFamily
