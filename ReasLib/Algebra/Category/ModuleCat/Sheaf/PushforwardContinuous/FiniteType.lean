/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings.FiniteType
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteType.Zero
public import ReasLib.Topology.Sheaves.Abelian.Over
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Topology.Sheaves.Functors
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite type under continuous pushforward

This file owns the topological part of finite generation under direct image. Reflection uses
only that the source topology is induced from the target. Preservation additionally uses a
closed image and local surjectivity of the map of ring sheaves.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace SheafOfModules.PushforwardContinuous

variable {X Y : TopCat.{u}}
variable {S : Y.Sheaf RingCat.{v}} {R : X.Sheaf RingCat.{v}}

variable [sourceHasWeakSheafifyOver : ∀ U : TopologicalSpace.Opens X,
  HasWeakSheafify ((Opens.grothendieckTopology X).over U) AddCommGrpCat.{v}]
variable [sourceWEqualsLocallyBijectiveOver : ∀ U : TopologicalSpace.Opens X,
  ((Opens.grothendieckTopology X).over U).WEqualsLocallyBijective AddCommGrpCat.{v}]
variable [targetHasWeakSheafifyOver : ∀ U : TopologicalSpace.Opens Y,
  HasWeakSheafify ((Opens.grothendieckTopology Y).over U) AddCommGrpCat.{v}]
variable [targetWEqualsLocallyBijectiveOver : ∀ U : TopologicalSpace.Opens Y,
  ((Opens.grothendieckTopology Y).over U).WEqualsLocallyBijective AddCommGrpCat.{v}]

namespace Inducing

end Inducing

namespace ClosedEmbedding

end ClosedEmbedding

end SheafOfModules.PushforwardContinuous
