/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Simplicial.Cartesian

/-!
# Cartesian modules on a ringed total localization

An `O`-module on `((C / K)_total, O)` is cartesian when every simplex-operator comparison
`f_φ^* F_m ⟶ F_n` is an isomorphism. Inverse and direct image of modules along the ringed
augmentation `a` are `toAmbient.modulePullback` and `toAmbient.modulePushforward`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open Functor Grothendieck
open RingedSite
open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe ι u v w

namespace RingedSite.Localization.AtSimplicialSR

open SemiRepresentableFamily
  (OverSite    
      overMap )

variable [UnivLE.{max ι u v, w}]

/- Cartesian modules on a simplicial ringed localization. -/

end RingedSite.Localization.AtSimplicialSR
