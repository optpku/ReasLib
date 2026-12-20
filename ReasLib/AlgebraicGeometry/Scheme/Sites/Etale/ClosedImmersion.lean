/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.CategoryTheory.Sites.Topos.Continuous
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ClosedImmersion.Complement
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.AbelianSupport
public import Mathlib.CategoryTheory.Sites.Pullback

/-!
# Closed immersions on the small étale site

For a closed immersion, `restrictsToTerminalOnComplement` is the condition that a
sheaf of sets pulls back to a sheaf isomorphic to the terminal sheaf on the open
complement. This expresses that away from the closed subscheme the sheaf has a
unique section over each étale object.
-/

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

/-- A sheaf of sets on the small étale site restricts to the terminal sheaf on the open
complement of a closed immersion. -/
def restrictsToTerminalOnComplement
    [HasWeakSheafify (closedImmersionComplement i).toScheme.smallEtaleTopology (Type u)]
    [∀ P : X.Etaleᵒᵖ ⥤ Type u,
      (Scheme.smallEtalePullback (closedImmersionComplement i).ι).op.HasLeftKanExtension P]
    (F : Sheaf X.smallEtaleTopology (Type u)) : Prop :=
  Nonempty
    (((Scheme.smallEtalePullback (closedImmersionComplement i).ι).sheafPullback
          (Type u) X.smallEtaleTopology
          (closedImmersionComplement i).toScheme.smallEtaleTopology).obj F ≅
      ⊤_ (Sheaf (closedImmersionComplement i).toScheme.smallEtaleTopology (Type u)))

end AlgebraicGeometry.Scheme.Etale
