/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.Presentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SchemePullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.EtaleLocal
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.PartialGradedMap

/-! # Fixed affine-étale presentations of relative Proj and its integral twists -/

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite
open SheafOfModules.RingedSite
noncomputable section
universe u
namespace AlgebraicGeometry.AlgebraicSpace.RelativeProj

variable {S : Scheme.{u}} {X P Q R : AlgebraicSpace S}

namespace EtalePresentation

variable {πP : P ⟶ X} {πQ : Q ⟶ X} {πR : R ⟶ X}

end EtalePresentation
end AlgebraicGeometry.AlgebraicSpace.RelativeProj
