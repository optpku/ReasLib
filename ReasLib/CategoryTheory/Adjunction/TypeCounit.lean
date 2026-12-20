/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# Sections of counits for adjunctions into `Type`

When the left adjoint of an adjunction into `Type` preserves the terminal
object, every component of its counit has a canonical section.  This is the
small categorical core behind several point-of-a-topos constructions.
-/

@[expose] public section

open CategoryTheory Limits

universe u v w

noncomputable section

namespace CategoryTheory.Adjunction

variable {C : Type u} [Category.{v} C]
variable {L : C ⥤ Type w} {R : Type w ⥤ C}

/-- The endofunctor `R ⋙ L` sends the terminal type to the terminal type when
the left adjoint `L` preserves terminal objects. -/
@[stacks 05UX "terminal comparison for a Type-valued adjunction"]
noncomputable def counitTerminalIso (adj : L ⊣ R)
  [PreservesLimit (Functor.empty.{0} C) L] :
    (R ⋙ L).obj PUnit.{w + 1} ≅ PUnit.{w + 1} := by
  -- Local instance justification (instance diamond): Mathlib exposes the
  -- right-adjoint limit theorem as a lemma, and the transported empty-diagram
  -- preservation is specific to this terminal-object construction.
  letI : PreservesLimitsOfSize R := adj.rightAdjoint_preservesLimits
  letI : PreservesLimit (Functor.empty.{0} (Type w) ⋙ R) L :=
    preservesLimit_of_iso_diagram L (Functor.emptyExt (Functor.empty.{0} C) _)
  exact ((R ⋙ L).mapIso Types.terminalIso).symm ≪≫
    PreservesTerminal.iso (R ⋙ L) ≪≫ Types.terminalIso

/-- The canonical point of `(R ⋙ L).obj PUnit` obtained by terminality. -/
@[stacks 05UX "canonical terminal point for a Type-valued adjunction"]
noncomputable def counitTerminalPoint (adj : L ⊣ R)
    [PreservesLimit (Functor.empty.{0} C) L] :
    (R ⋙ L).obj PUnit.{w + 1} :=
  (counitTerminalIso adj).inv PUnit.unit

end CategoryTheory.Adjunction
