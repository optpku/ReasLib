/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Sheaves.PUnit

/-!
# Sheaves on indiscrete spaces

On an indiscrete space, a morphism of sheaves is determined by its component on the top open.
This file packages the reconstruction and extensionality API for sheaves valued in an arbitrary
category.  Module sheaves have a richer linear version in
`Algebra.Category.ModuleCat.Sheaf.Indiscrete`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace

noncomputable section

universe u v w

namespace TopCat.Sheaf.Indiscrete

variable {X : TopCat.{w}} [IndiscreteTopology X]
variable {C : Type u} [Category.{v} C]

/-- The component on an open of a sheaf morphism reconstructed from its component on the top
open. -/
noncomputable def homOfTopApp (G H : TopCat.Sheaf C X)
    (t : G.obj.obj (op (⊤ : Opens X)) ⟶ H.obj.obj (op ⊤))
    (U : (Opens X)ᵒᵖ) : G.obj.obj U ⟶ H.obj.obj U :=
  @dite (G.obj.obj U ⟶ H.obj.obj U) (U = op (⊤ : Opens X))
    (Classical.propDecidable _)
    (fun hU ↦
      Eq.mp (congrArg (fun V ↦ G.obj.obj V ⟶ H.obj.obj V) hU).symm t)
    (fun hU ↦
      (H.isTerminalOfEqEmpty
        ((Opens.eq_bot_or_top (unop U)).resolve_right
          (fun h ↦ hU (congrArg op h)))).from (G.obj.obj U))

end TopCat.Sheaf.Indiscrete
