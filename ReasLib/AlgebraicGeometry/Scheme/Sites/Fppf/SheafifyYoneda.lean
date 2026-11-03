/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.CategoryTheory.Yoneda
public import ReasLib.AlgebraicGeometry.Scheme.Reduction.Over
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.ChosenPresentation
public import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable

/-! Sheafified Yoneda constructions for the chosen big fppf site. -/

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open CategoryTheory.Functor
open AlgebraicGeometry.ChosenBigFppfSite
open Opposite
noncomputable section
universe u v
namespace AlgebraicGeometry
namespace ChosenBigFppfSite

end ChosenBigFppfSite
end AlgebraicGeometry
