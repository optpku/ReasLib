/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Immersion.Noetherian

/-!
# Noetherian closed subschemes

This file supplies the canonical locally Noetherian and Noetherian instances for the closed
subscheme cut out by an ideal sheaf.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- The closed subscheme cut out by an ideal sheaf on a locally Noetherian scheme is locally
Noetherian. -/
instance subschemeIsLocallyNoetherian {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) : IsLocallyNoetherian I.subscheme :=
  IsLocallyNoetherian.of_isImmersion I.subschemeι

end AlgebraicGeometry.Scheme.IdealSheafData
