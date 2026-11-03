/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.InternalHom.Finiteness
public import ReasLib.AlgebraicTopology.SimplicialObject.InternalHom.RepresentableBy.Variance
public import ReasLib.AlgebraicTopology.SimplicialObject.InternalHom.Pushout.IsPullback
public import ReasLib.AlgebraicTopology.SimplicialSet.Subcomplex.AdjoinSimplex
public import ReasLib.AlgebraicTopology.SimplicialSet.Subcomplex.Filtration.Finite
public import ReasLib.CategoryTheory.Sites.Hypercovering.FixedTarget
public import ReasLib.CategoryTheory.Sites.Hypercovering.Category
public import ReasLib.CategoryTheory.Sites.Hypercovering.Refinement

/-!
# Restriction maps on internal homs into hypercoverings

The reusable core is the covering property for restriction across a simplicial cell attachment.
Single-simplex extensions and finite subcomplex inclusions are its canonical simplicial-set
specializations.
-/

@[expose] public section

noncomputable section

universe w v u

namespace CategoryTheory.Hypercovering.InternalHom

open CategoryTheory.Limits Opposite
open SemiRepresentableFamily.OverFamily
open scoped CategoryTheory.SemiRepresentableFamily Simplicial

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [HasPullbacks C] {X : C}

namespace PrecompZero

end PrecompZero

namespace IsRefinementExtension

end IsRefinementExtension

end CategoryTheory.Hypercovering.InternalHom
