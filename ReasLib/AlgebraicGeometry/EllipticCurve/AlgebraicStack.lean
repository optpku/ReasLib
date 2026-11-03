/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.CategoryTheory.Fibered.Groupoids.Diagonal.Construction
public import ReasLib.CategoryTheory.Fibered.RelativelyRepresentable.BaseChange
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoids
public import ReasLib.AlgebraicGeometry.GroupoidsOver.SmoothOnSchemes
public import ReasLib.AlgebraicGeometry.EllipticCurve.Moduli
public import ReasLib.AlgebraicGeometry.EllipticCurve.FiberProduct

/-!
# Algebraic-stack condition for the moduli of elliptic curves

The condition consists of étale descent, a scheme-representable diagonal,
and a smooth surjective scheme atlas.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.EllipticCurve.Moduli

end AlgebraicGeometry.EllipticCurve.Moduli
