/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Differentials
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.CommRingHom

/-!
# Relative differentials of a morphism of algebraic spaces

The sheaf `Ω_{X/Y}` of a morphism of algebraic spaces is the sheafification of the
relative differentials of `commInverseImageStructureSheafMap f`, the inverse-image form of
`f^♯` from `ringedToposHom f`. The universal `Y`-derivation is `d_{X/Y} : 𝒪_X ⟶ Ω_{X/Y}`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open PresheafOfModulesOfCommRing.DifferentialsConstruction

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

namespace Hom

end Hom

end AlgebraicGeometry.AlgebraicSpace
