/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.LocalHypercover
public import ReasLib.CategoryTheory.Sites.Presheaf.Terminal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Hypercoverings of the terminal presheaf

This leaf owns the canonical terminal augmentation and the specialization of a presheaf-target
hypercovering to the terminal presheaf. No sheafification hypothesis is needed for this data.
-/

@[expose] public section

noncomputable section

universe w v u

namespace CategoryTheory

open Opposite
open scoped CategoryTheory.SemiRepresentableFamily

variable {C : Type u} [Category.{v} C]

namespace HypercoveringOf

/-- The canonical augmentation of a simplicial semi-representable family to the terminal
presheaf. -/
def terminalAugmentation (L : SimplicialObject (SR(C))) :
    hypercoveringPresheaf L ⟶
      (SimplicialObject.const (Cᵒᵖ ⥤ Type (max w v))).obj (Presheaf.terminal C) :=
  ((hypercoveringPresheaf L).augmentOfIsTerminal (Presheaf.terminalIsTerminal C)).hom

namespace Terminal

variable (J : GrothendieckTopology C)

/-- The degree-`0` local-surjectivity condition for a site-level hypercovering. -/
abbrev ZeroLocallySurjective (simplicial : SimplicialObject (SR(C))) : Prop :=
  HypercoveringOf.ZeroLocallySurjective J simplicial (terminalAugmentation simplicial)

end Terminal

end HypercoveringOf

end CategoryTheory
