/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Etale.Neighborhood.Square
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.LocalGeneration
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.OneStepDevissageAtAmbientPoint.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.Cancellation

/-!
# Finite presentation after an elementary étale refinement

This file compares finite presentation before and after a pointed elementary
étale refinement carrying an ambient-point one-step dévissage.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules.OneStepDevissageAtAmbientPoint

variable {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f]
  (F : X.Modules) [h_quasicoherent : F.IsQuasicoherent]
  [h_finiteType : F.IsFiniteType] (x : X)
  (square : Scheme.EtaleNeighborhood.Elementary.RefinementSquare f x)
  [h_refined_finiteType : LocallyOfFiniteType (Over.mk square.map).hom]

end AlgebraicGeometry.Scheme.Modules.OneStepDevissageAtAmbientPoint
