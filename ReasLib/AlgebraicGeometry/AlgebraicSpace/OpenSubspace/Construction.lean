/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import ReasLib.CategoryTheory.MorphismProperty.Representable.MonoDiagonal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Atlas.Input
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OpenSubspace.Support

/-! # The actual open subspace determined by an open set of points

The carrier contains precisely those scheme-valued sections whose image lies in the
specified open. Its atlas is the corresponding open restriction of the original input atlas.
-/

@[expose] public section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
noncomputable section
universe u
namespace AlgebraicGeometry.AlgebraicSpace.OpenSubspace.Construction

variable {S : Scheme.{u}} (X : AlgebraicSpace S) 

variable {X W}

end AlgebraicGeometry.AlgebraicSpace.OpenSubspace.Construction

namespace AlgebraicGeometry.AlgebraicSpace.OpenSubspace
variable {S : Scheme.{u}} {X : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.OpenSubspace
