/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import ReasLib.AlgebraicGeometry.Surface.Rationality
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.Genus
public import ReasLib.CategoryTheory.Limits.Over.Products
import StacksCheckRecall

/-!
# Exercise 111.61.6

Over an algebraically closed field, which of four classes of surfaces contains a
rational surface: products of smooth projective curves, such products with a
positive-genus factor, degree-4 hypersurfaces in `ℙ³`, and smooth degree-4
hypersurfaces in `ℙ³`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Curve

/- Exercise 111.61.6 (1): over an algebraically closed field `k`, the class of
surfaces `S = C₁ ⨯ C₂` with `C₁` and `C₂` smooth projective curves contains a
rational surface. -/

/- Exercise 111.61.6 (2): over an algebraically closed field `k`, if `C₁` and `C₂`
are smooth projective curves and the genus of `C₁` is positive, then the product
`C₁ ⨯ C₂` is not rational. -/

end AlgebraicGeometry.Curve

namespace AlgebraicGeometry.ProjectiveSpace.Hypersurface

/- Exercise 111.61.6 (3): over an algebraically closed field `k`, the class of
hypersurfaces `S ⊂ ℙ³` of degree `4` contains a rational surface. -/

/- Exercise 111.61.6 (4): over an algebraically closed field `k`, no smooth
hypersurface `S ⊂ ℙ³` of degree `4` is rational. -/

end AlgebraicGeometry.ProjectiveSpace.Hypersurface
