/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalScheme.ChosenFppf.Points
public import ReasLib.AlgebraicGeometry.FormalScheme.FunctorOfPoints
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Basic
public import Mathlib.CategoryTheory.Equivalence

/-!
# Formal schemes as formal algebraic spaces

Over a terminal base, the points functor embeds bounded formal schemes into
formal algebraic spaces and is an equivalence onto its essential image.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AlgebraicGeometry.FormalScheme

end AlgebraicGeometry.FormalScheme
