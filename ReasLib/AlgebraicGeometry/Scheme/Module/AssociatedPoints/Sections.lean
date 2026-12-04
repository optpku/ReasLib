/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.WeaklyAssociatedPoints.FiniteGeneration
public import ReasLib.AlgebraicGeometry.Scheme.Module.WeaklyAssociatedPoints.Sections

/-!
# Imports for associated points and sections of scheme modules

This module re-exports the weakly associated-point imports used with
sections of quasi-coherent sheaves. The comparison with ordinary associated
points uses finite generation of the maximal ideals in the local rings,
which holds when the scheme is locally Noetherian.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (ℱ : X.Modules) [ℱ.IsQuasicoherent] [IsLocallyNoetherian X]

end AlgebraicGeometry.Scheme.Modules
