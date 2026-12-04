/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LocalAcyclicity
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Étale local acyclicity and smooth morphisms

This module reexports the smooth morphism API together with the local acyclicity
setup for abelian étale sheaves. The latter includes constant `ℤ/nℤ` coefficients
and the construction that places an étale sheaf in degree zero.
-/

open CategoryTheory AlgebraicGeometry

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
