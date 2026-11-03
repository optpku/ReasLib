/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous.FiniteType
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedImmersion
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.PushforwardStalk
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite-type modules under a closed embedding

The reusable core separates the two directions. Reflection needs only an inducing underlying
map. Preservation needs a closed embedding and local surjectivity of the structure-sheaf map.
The closed-immersion API is a thin specialization that supplies these hypotheses automatically.
-/

@[expose] public section

open AlgebraicGeometry.RingedSpace.Hom

open CategoryTheory
open AlgebraicGeometry
open scoped RingedSpace.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Hom.ModulePushforward

variable {X Z : RingedSpace.{u}}

namespace Inducing

end Inducing

namespace ClosedEmbedding

end ClosedEmbedding

end AlgebraicGeometry.RingedSpace.Hom.ModulePushforward

namespace AlgebraicGeometry.RingedSpace.IsClosedImmersion

variable {X Z : RingedSpace.{u}}

variable (i : Z ⟶ X) [RingedSpace.IsClosedImmersion i]
variable (F : Z.Modules) [F.IsFiniteType]

end AlgebraicGeometry.RingedSpace.IsClosedImmersion
