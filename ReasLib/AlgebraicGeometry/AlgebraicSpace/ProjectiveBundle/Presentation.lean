/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveBundle.Presentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ProjectiveBundle.Lift
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.InvertibleQuotient.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Glueing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.ClosedImmersion

/-!
# Symmetric presentations of projective bundles of algebraic spaces

A symmetric presentation of `π : 𝐏(ℰ) ⟶ X` is an étale-local scheme-level
symmetric presentation of the relative projective bundle of `ℰ`. The tautological
invertible quotient `π^* ℰ ⟶ 𝒪(1)` is stored on the total space and compared with
the scheme tautological quotient along the chart.
-/

@[expose] public section

-- Public constructions unfold private chart computations without publishing those helpers.
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalCategory.isInvertibleObject
open CategoryTheory.InvertibleQuotient 
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry
namespace AlgebraicSpace
namespace ProjectiveBundle

variable {S : Scheme.{u}} {X P : AlgebraicSpace S}  

namespace SymmetricPresentation

section

end

end SymmetricPresentation

end ProjectiveBundle
end AlgebraicSpace
end AlgebraicGeometry
