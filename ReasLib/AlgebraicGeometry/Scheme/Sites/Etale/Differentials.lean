/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.CommRingedHom
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Differentials
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.Quasicoherent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Differentials

/-!
# Relative differentials on the small étale site

The associated étale sheaf of scheme differentials is canonically isomorphic to
the relative differentials of the induced morphism of small étale ringed sites,
compatibly with universal derivations.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme.AssociatedModule
open Scheme.Etale.Small
open scoped AlgebraicGeometry RelativeDerivation

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale.Small

variable {X Y : Scheme.{u}}

end AlgebraicGeometry.Scheme.Etale.Small
