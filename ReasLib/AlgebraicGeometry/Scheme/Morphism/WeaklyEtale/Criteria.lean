/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Basic

/-!
# Sufficient conditions for weak étaleness

A morphism of schemes is weakly étale if both the morphism and its diagonal
are flat. This module gives named lemmas for two sufficient conditions: being
an open immersion or being étale. The open immersion case uses the fact that
open immersions are étale.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.WeaklyEtale

/-- An open immersion of schemes is weakly étale. -/
theorem of_isOpenImmersion {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsOpenImmersion f] : WeaklyEtale f :=
  AlgebraicGeometry.WeaklyEtale.instOfEtale f

/-- An étale morphism of schemes is weakly étale. -/
theorem of_etale {X Y : Scheme.{u}}
    (f : X ⟶ Y) [Etale f] : WeaklyEtale f :=
  AlgebraicGeometry.WeaklyEtale.instOfEtale f

end AlgebraicGeometry.WeaklyEtale
