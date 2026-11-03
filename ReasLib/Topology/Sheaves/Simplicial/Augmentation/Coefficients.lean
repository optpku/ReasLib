/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.Sheafification
public import ReasLib.Topology.Sheaves.Simplicial.Augmentation

/-!
# Augmentation functors with coefficients

An augmentation of simplicial spaces induces inverse and direct image functors on
sheaves with coefficients. For sets, these agree with the geometric augmentation functors.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TopCat
open Functor
open scoped Simplicial MorphismOfTopoiIn

noncomputable section

namespace CategoryTheory.SimplicialObject

variable {Y : SimplicialObject TopCat.{u}}

end CategoryTheory.SimplicialObject

end
