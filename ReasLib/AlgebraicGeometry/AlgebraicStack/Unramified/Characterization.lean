/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Unramified
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoids.Hom
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Flat
public import ReasLib.AlgebraicGeometry.GroupoidsOver.LocallyOfFinitePresentation
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Basic

/-!
# Characterizations of unramified morphisms of algebraic stacks

Unramifiedness is equivalent to the DM condition together with unramifiedness
of every étale algebraic-space comparison on arbitrary algebraic-space
pullbacks, and to the existence of an unramified comparison on one fppf
algebraic-space cover of the target.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Bicategory
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.Unramified

namespace forallEtaleOnPullbacks

end forallEtaleOnPullbacks

namespace existsFppfEtaleSquare

end existsFppfEtaleSquare

end AlgebraicGeometry.AlgebraicStack.Unramified
