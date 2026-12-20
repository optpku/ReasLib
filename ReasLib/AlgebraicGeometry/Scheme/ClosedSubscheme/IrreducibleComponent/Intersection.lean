/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.IrreducibleComponent

/-!
# Reduced components and their scheme-theoretic intersections

This module gives an ambient ideal-sheaf presentation of the reduced irreducible components of a
closed subscheme and of finite scheme-theoretic intersections of those components.
-/

@[expose] public section

open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}}

noncomputable section

/-- The reduced irreducible component of `D.subscheme` indexed by `i`, regarded as a closed
subscheme of the ambient scheme. -/
noncomputable def reducedComponent (D : X.IdealSheafData)
    (i : irreducibleComponents D.subscheme) : X.IdealSheafData :=
  (vanishingIdeal (D.subscheme.irreducibleComponentClosed i)).map D.subschemeι

/-- The scheme-theoretic intersection of the reduced components selected by the finite set `J`. -/
noncomputable def componentIntersection (D : X.IdealSheafData)
    (J : Finset (irreducibleComponents D.subscheme)) : X.IdealSheafData :=
  ⨆ j : J, D.reducedComponent j

end

end AlgebraicGeometry.Scheme.IdealSheafData
