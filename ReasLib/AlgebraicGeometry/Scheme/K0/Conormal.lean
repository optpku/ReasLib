/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.K0.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.K0.VectorBundle
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Conormal sheaves and K-theory

This module re-exports closed immersions and the theory of conormal sheaves
and their comparison maps, together with pullback in K-theory and the
Grothendieck group of vector bundles. For a closed immersion with ideal
sheaf `I`, the conormal sheaf is `I / I²` on the closed subscheme.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {Z X : Scheme.{u}}

end AlgebraicGeometry.Scheme.Hom
