/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.Ring.Sheaf.Localization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf.CommRing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SheafificationCoefficients
public import ReasLib.AlgebraicGeometry.Scheme.Module.RegularSection

/-!
# Meromorphic functions on algebraic spaces

The sheaf of meromorphic functions `𝒦_X` on the small étale site of an algebraic space `X` is
the sheafification of the objectwise localization of the universe-lifted commutative structure
sheaf at the multiplicative sets of regular sections. A meromorphic function on `X` is a global
section of `𝒦_X`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace
