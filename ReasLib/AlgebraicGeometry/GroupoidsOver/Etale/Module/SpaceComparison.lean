/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Module.Restriction
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Module.Composition
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.InverseImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoids.Hom
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Module.SpacePushforward
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Adjunction
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.RepresentedSections
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.ModuleAdjunction
public import ReasLib.CategoryTheory.Sites.Topos.InternalModule

/-!
# Algebraic-space comparison morphisms of étale modules

A 2-commutative triangle of groupoid fibrations with algebraic-space
presentations gives a comparison between small étale module pullback and
restriction of inverse image. The comparison is the mate of the restricted
unit, transported along the given 2-isomorphism.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Functor Opposite
open FiberedCategoryOver.Groupoids
open RingedSite.Hom
open CategoryTheory.Limits
open CategoryTheory.Sheaf.InternalModule
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

section RepresentedBigLimit

variable {Ucfg Vcfg : GroupoidsOver S} (a : Ucfg ⟶ Vcfg) {U V : AlgebraicSpace S}

variable (W : AlgebraicSpace.smallEtaleSite V)

end RepresentedBigLimit

end AlgebraicGeometry.GroupoidsOver
