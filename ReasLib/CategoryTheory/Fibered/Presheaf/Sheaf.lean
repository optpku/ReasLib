/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.Sheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Extension.Standard.Sheaf
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic
public import ReasLib.CategoryTheory.Fibered.InheritedTopology

/-!
# Sheaves on a category fibred in groupoids

A presheaf on a category fibred in groupoids over `(Sch/S)_fppf` is a sheaf
for a standard topology `τ` when it is a sheaf on the associated inherited
site. The corresponding sheaf category is mathlib's `Sheaf` for that topology.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u v w uA wA

namespace AlgebraicGeometry.FiberedInGroupoids

/-- A presheaf on a category fibred in groupoids over `(Sch/S)_fppf` is a sheaf
for the standard topology `τ` when it is a sheaf on the associated inherited
`τ`-site. -/
abbrev IsSheafFor {S : Scheme.{u}} {𝒳 : Type v} [Category.{w} 𝒳]
    (p : 𝒳 ⥤ Over S) [Functor.IsFibered.InGroupoids p] (τ : StandardTopology)
    {A : Type uA} [Category.{wA} A] (F : 𝒳ᵒᵖ ⥤ A) : Prop :=
  Presheaf.IsSheaf (p.inheritedTopology (τ.overTopology S)) F

/-- The category of `A`-valued sheaves on the associated `τ`-site of a category
fibred in groupoids over `(Sch/S)_fppf`. -/
abbrev Sheaves {S : Scheme.{u}} {𝒳 : Type v} [Category.{w} 𝒳]
    (p : 𝒳 ⥤ Over S) [Functor.IsFibered.InGroupoids p] (τ : StandardTopology)
    (A : Type uA) [Category.{wA} A] :=
  Sheaf (p.inheritedTopology (τ.overTopology S)) A

end AlgebraicGeometry.FiberedInGroupoids
