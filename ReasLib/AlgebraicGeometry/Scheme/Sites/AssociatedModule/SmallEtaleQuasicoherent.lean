/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.InternalHom
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.Properties

/-!
# Quasi-coherent modules on the small étale site

This module records closure properties of quasi-coherent module sheaves on the
small étale site of a scheme.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.ObjectProperty
open AlgebraicGeometry
open Scheme.Etale.Small
open scoped SheafOfModules.RingedSite

noncomputable section

universe u v w

namespace AlgebraicGeometry.Scheme.AssociatedModule.SmallEtaleQuasicoherent

end AlgebraicGeometry.Scheme.AssociatedModule.SmallEtaleQuasicoherent
