/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.InducedTopology
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.SetTheory.Cardinal.Basic
public import ReasLib.AlgebraicGeometry.FormalScheme.Scheme
public import ReasLib.AlgebraicGeometry.Scheme.SmallBoundClosed
public import ReasLib.AlgebraicGeometry.FormalSpectrum.WeaklyAdmissible

@[expose] public section

universe u

noncomputable section

open CategoryTheory Opposite TopCat Topology TopologicalSpace
open TopologicalRing
open scoped Cardinal

namespace AlgebraicGeometry.McQuillan

namespace FormalScheme

end FormalScheme

end AlgebraicGeometry.McQuillan
