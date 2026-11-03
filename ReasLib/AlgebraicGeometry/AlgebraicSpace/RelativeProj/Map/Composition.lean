/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.Map.Chart

/-! # Composition of canonical partial relative-Proj maps -/

@[expose] public section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.AlgebraicSpace SheafOfModules.RingedSite
noncomputable section
universe u
namespace AlgebraicGeometry.AlgebraicSpace.RelativeProj.Map

variable {S : Scheme.{u}} {X P Q R : AlgebraicSpace S}

variable {πP : P ⟶ X} {πQ : Q ⟶ X} {πR : R ⟶ X}

end AlgebraicGeometry.AlgebraicSpace.RelativeProj.Map
