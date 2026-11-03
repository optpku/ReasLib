/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.Ringed
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.Morphism
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.DirectImage
public import ReasLib.AlgebraicGeometry.GroupoidsOver.RingedTopos

/-!
# Ringed morphisms on restricted and ambient sites

Smooth and flat morphisms induce cocontinuous functors on the corresponding
restricted sites. Their structure-presheaf comparisons determine morphisms of
ringed topoi. The explicit sheafification, coefficient-composition, and
Kan-extension premises express the bounded-site size convention.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver CategoryTheory
open CategoryTheory.Functor Opposite
open FiberedCategoryOver.Groupoids
open RingedSite.Cocontinuous
open scoped Bicategory MorphismOfTopoiIn

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}

end AlgebraicGeometry.AlgebraicStack
