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

Every open immersion is étale. The Mathlib instance for étale morphisms
therefore supplies weak étaleness, including flatness of the diagonal.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.WeaklyEtale

/-- An open immersion of schemes is weakly étale. -/
theorem of_isOpenImmersion {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsOpenImmersion f] : WeaklyEtale f :=
  AlgebraicGeometry.WeaklyEtale.instOfEtale f

end AlgebraicGeometry.WeaklyEtale
