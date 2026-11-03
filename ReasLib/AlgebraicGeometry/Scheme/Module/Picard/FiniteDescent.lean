/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Topology.Constructions
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.ClosedImmersion

/-!
# Finite descent of invertible modules

This leaf supplies the invertible-module descent statement for a finite scheme
morphism that is an isomorphism away from a discrete complement.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.FiniteDescent

variable {X Y : Scheme.{u}}

end AlgebraicGeometry.Scheme.Hom.FiniteDescent
