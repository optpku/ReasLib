/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.IdealPower
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IdealSubobject.Pullback

/-!
# Degree-n pieces of the conormal algebra of an immersion

For an immersion `i : Z ⟶ X` of algebraic spaces, the coborder closed
immersion `Z ⟶ X \ ∂Z` has kernel ideal `I`. The degree-`n` piece
`C_{Z/X, n}` is the pullback to `Z` of the successive quotient `I^n / I^{n+1}`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ConormalAlgebra

variable {S : Scheme.{u}} {Z X : AlgebraicSpace S} (i : Z ⟶ X) [IsImmersion i]

end AlgebraicGeometry.AlgebraicSpace.ConormalAlgebra

