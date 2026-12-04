/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Surface.CubicQuartic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IsScheme
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Modification
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PuncturedSpectrum
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Modifications and scheme representability of algebraic spaces

This module re-exports material on scheme representability and on modifications,
which are proper birational morphisms of integral algebraic spaces. It also
re-exports the coordinate ring of the cubic-quartic surface and the open immersion
of a local ring's punctured spectrum into its spectrum, viewed as algebraic spaces.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.CubicQuarticSurface

end AlgebraicGeometry.CubicQuarticSurface

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace
