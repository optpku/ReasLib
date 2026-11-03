/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.ProRealization
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.Linearity
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.FourierMukai.Kernel
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.FourierMukai.Naturality

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.ObjectProperty
open AlgebraicGeometry
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [Field k] {X Y : Scheme.{u}}
variable (x : X ⟶ Spec (CommRingCat.of k)) (y : Y ⟶ Spec (CommRingCat.of k))

section

variable [IsNoetherian X]
variable [QuasiCompact (Limits.pullback.snd x y)] [QuasiSeparated (Limits.pullback.snd x y)]

end

end AlgebraicGeometry.Scheme
