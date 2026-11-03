/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ProjectiveBundle.Presentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.InvertibleQuotient.Conormal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.Tensor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.DescentHom
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.SchemeComparison
public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveBundle.ConormalAtlas

/-! # Conormal comparison for sections of projective bundles -/

@[expose] public section

-- Public constructions unfold private chart computations without publishing those helpers.
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalCategory.isInvertibleObject
open CategoryTheory.InvertibleQuotient
open AlgebraicGeometry.AlgebraicSpace

noncomputable section
universe u

namespace AlgebraicGeometry
namespace AlgebraicSpace
namespace ProjectiveBundle
namespace SymmetricPresentation

variable {S : Scheme.{u}} {X P : AlgebraicSpace S}  

end SymmetricPresentation
end ProjectiveBundle
end AlgebraicSpace
end AlgebraicGeometry
