/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.RelativeDualizing.ProperFlat
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.RingedSpace.ModuleDerived.KFlat
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

/- Lemma 48.28.7: let `S` be a quasi-compact and quasi-separated scheme and let
`f : X ⟶ S` be a proper flat morphism of finite presentation. The relative dualizing
complex associated to a chosen right adjoint of derived quasicoherent pushforward,
together with the chosen diagonal-adjunction isomorphism, is a relative dualizing complex. -/

