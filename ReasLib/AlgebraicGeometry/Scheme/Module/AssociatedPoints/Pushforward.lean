/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.WeaklyAssociatedPoints.FiniteGeneration
public import ReasLib.AlgebraicGeometry.Scheme.Module.WeaklyAssociatedPoints.Pushforward
import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Affine
import ReasLib.AlgebraicGeometry.Scheme.Module.WeaklyAssociatedPoints.Support

/-!
# Associated points under pushforward

This file excludes associated points outside the range of a quasi-compact and quasi-separated
morphism and compares associated and weakly associated points under affine pushforward from a
locally Noetherian scheme.
-/

@[expose] public section

open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.Pushforward

variable {X S : Scheme.{u}}

end AlgebraicGeometry.Scheme.Modules.Pushforward

namespace AlgebraicGeometry.Scheme.Modules.AffinePushforward

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsAffineHom f]
variable (ℱ : X.Modules) [ℱ.IsQuasicoherent] [IsLocallyNoetherian X]

end AlgebraicGeometry.Scheme.Modules.AffinePushforward
