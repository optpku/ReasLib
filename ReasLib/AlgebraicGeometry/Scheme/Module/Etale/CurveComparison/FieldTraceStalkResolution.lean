/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FieldFiniteHomStalk
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.InjectiveTargetAugmentation
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.ResidualNormalizedRootsTrace

@[expose] public section
open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u

namespace FieldTraceStalkResolution
variable (k : Type u) [Field k] (n : ℕ) [hn : NeZero n]
abbrev A := ActualRootsModule.Coeff.{u} n

variable [∀ Y : Scheme.{u}, HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} (A.{u} n))]
variable [∀ Y : Scheme.{u}, EnoughInjectives (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} (A.{u} n)))]

abbrev stalk := FieldFiniteHomStalk.stalk k (A.{u} n)

variable {D : Type*} [Category* D] [Abelian D]
variable (F : ModuleCat.{u + 1} (A.{u} n) ⥤ D) [F.Additive]

end FieldTraceStalkResolution
