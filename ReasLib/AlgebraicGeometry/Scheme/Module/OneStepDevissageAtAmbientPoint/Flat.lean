/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.Scheme.Etale.Neighborhood.Square
public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat.Descent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.Module.OneStepDevissageAtAmbientPoint
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.LocalGeneration
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pullback

/-!
# Flatness in one-step dévissages after elementary étale refinement
-/

@[expose] public section

open CategoryTheory Filter
open scoped AlgebraicGeometry Topology

universe u

namespace AlgebraicGeometry.Scheme.Modules.OneStepDevissageAtAmbientPoint

variable {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f]
  (F : X.Modules) [h_quasicoherent : F.IsQuasicoherent]
  [h_finiteType : F.IsFiniteType] (x : X)
  (square : Scheme.EtaleNeighborhood.Elementary.RefinementSquare f x)
  [h_refined_finiteType : LocallyOfFiniteType (Over.mk square.map).hom]

end AlgebraicGeometry.Scheme.Modules.OneStepDevissageAtAmbientPoint
