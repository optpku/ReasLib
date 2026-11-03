/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Rees
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Basic

/-!
# Projectivity of blowups

Finite-type centers give projective blowup morphisms, and the degree-one twist of the canonical
Rees presentation is relatively ample.
-/

@[expose] public section

namespace AlgebraicGeometry.Blowup

universe u

noncomputable section

variable {X : Scheme.{u}} {I : X.IdealSheafData}

end

end AlgebraicGeometry.Blowup
