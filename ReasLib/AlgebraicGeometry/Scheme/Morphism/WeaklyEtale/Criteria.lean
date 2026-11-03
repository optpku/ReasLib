/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Basic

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
