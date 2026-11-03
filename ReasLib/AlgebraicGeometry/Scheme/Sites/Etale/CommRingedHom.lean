/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.CommRing
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.UniverseLift
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Ringed

/-!
# Commutative small étale ringed morphisms

The morphism of commutative ringed-site presentations associated to a scheme morphism is the
small-étale base-change functor together with the universe-lifted global-sections maps of the
fibre-product projections.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry
open Scheme.AssociatedModule

noncomputable section

universe u

namespace Scheme.Etale.Small

variable {X Y : Scheme.{u}}

end Scheme.Etale.Small
