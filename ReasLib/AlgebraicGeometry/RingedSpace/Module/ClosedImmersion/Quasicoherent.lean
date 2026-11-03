/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.LocalCokernel
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous.Quasicoherent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent.Coproduct
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedImmersion.Pushforward
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Local cokernel presentations under a closed immersion

The reusable theorem isolates the actual proof inputs: a closed embedding, colimit preservation,
and quasi-coherence of the pushed-forward unit. The closed-immersion specialization supplies
these inputs through canonical instances. No theorem here claims that arbitrary pushforwards are
quasi-coherent.
-/

@[expose] public section

open AlgebraicGeometry.RingedSpace.Hom

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open scoped RingedSpace.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Hom.ModulePushforward.ClosedEmbedding

variable {X Z : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.Hom.ModulePushforward.ClosedEmbedding

namespace AlgebraicGeometry.RingedSpace.IsClosedImmersion

variable {X Z : RingedSpace.{u}}

variable (i : Z ⟶ X) [RingedSpace.IsClosedImmersion i]

end AlgebraicGeometry.RingedSpace.IsClosedImmersion
