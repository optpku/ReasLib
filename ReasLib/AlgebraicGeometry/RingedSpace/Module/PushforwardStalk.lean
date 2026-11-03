/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Sheaves.LocallySurjective
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Stalk maps and module pushforward

This file records the stalk bridge that depends only on an inducing underlying map and local
surjectivity of the structure-sheaf map. It therefore belongs to general pushforward
infrastructure rather than to closed immersions.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Hom

variable {X Z : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.Hom
