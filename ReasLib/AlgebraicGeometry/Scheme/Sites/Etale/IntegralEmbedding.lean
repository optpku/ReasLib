/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Integral.Complement
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SheafPullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.AbelianSupport
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective

/-!
# Étale sheaves on the complement of an integral image

An integral morphism has closed image. This module defines the condition on a
set-valued étale sheaf that its inverse image along the open complement of
that image is isomorphic to the terminal sheaf. The condition says that the
restriction has exactly one section over each object of the complement’s
small étale site.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- A sheaf of sets restricts to the terminal sheaf on the complement of an integral image. -/
def restrictsToTerminalOnImageComplement [IsIntegralHom f]
    (F : Sheaf Y.smallEtaleTopology (Type u)) : Prop :=
  Nonempty
    (((Scheme.smallEtalePullback (integralImageComplement f).ι).sheafPullback
        (Type u) Y.smallEtaleTopology
        (integralImageComplement f).toScheme.smallEtaleTopology).obj F ≅
      ⊤_ (Sheaf (integralImageComplement f).toScheme.smallEtaleTopology (Type u)))

variable [IsIntegralHom f] [UniversallyInjective f]

end AlgebraicGeometry.Scheme.Etale
