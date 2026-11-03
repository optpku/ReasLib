/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Associated.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Point.Quasicoherent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous.Quasicoherent
import Mathlib.Tactic.CrossRefAttribute

/-!
# Quasi-coherence of associated module sheaves

Associated module sheaves are quasi-coherent because module sheaves on a ringed point are
quasi-coherent and pullback preserves quasi-coherence. This file owns the quasi-coherent codomain
lift and its colimit-preservation instance.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Module.Associated

variable {X : RingedSpace.{u}} {R : Type u} [CommRing R]

end AlgebraicGeometry.RingedSpace.Module.Associated
