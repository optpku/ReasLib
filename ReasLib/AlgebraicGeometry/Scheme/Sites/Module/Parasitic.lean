/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.CommRing
public import ReasLib.AlgebraicGeometry.Scheme.Sites.ChosenPresentation.Standard
public import ReasLib.AlgebraicGeometry.Scheme.Sites.OverStructurePresheaf

/-!
# Parasitic presheaves of modules

This module defines two objectwise vanishing properties for presheaves of
modules on the standard big sites over a scheme.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry

universe u

namespace PresheafOfModules

variable {S : Scheme.{u}}

/-- A module presheaf over `S` is parasitic one when it vanishes on every
scheme flat over `S`. -/
def IsParasiticOne
    (ℱ : PresheafOfModules.{u} (ringPresheaf S.overStructurePresheaf)) : Prop :=
  ∀ U : Over S, Flat U.hom → IsZero (ℱ.obj (op U))

namespace IsParasiticOne

end IsParasiticOne

/-- A module presheaf over `S` is parasitic for `τ` when it vanishes on every
member of every `τ`-cover of `S`. -/
def IsParasitic
    (ℱ : PresheafOfModules.{u} (ringPresheaf S.overStructurePresheaf))
    (τ : StandardTopology) : Prop :=
  ∀ (𝒰 : Scheme.Cover.{u} τ.precoverage S) (i : 𝒰.I₀),
    IsZero (ℱ.obj (op (Over.mk (𝒰.f i))))

namespace IsParasitic

end IsParasitic

end PresheafOfModules
