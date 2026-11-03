/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Simplicial.DerivedGlobalSections
public import stacks_project.Chap85.Lemma_85_18_2_Adjunction

/-!
# Derived global-sections comparison for a hypercovering of modules

If `K` is a hypercovering of the terminal presheaf, derived global sections of
`O_C`-modules identify after `Ra_*` with derived global sections on
`(C / K)_total`. The canonical comparison
`RΓ(C, -) ⟶ La^* ⋙ RΓ((C / K)_total, -)` is the derived unit of `La^* ⊣ Ra_*`
followed by that Leray identification.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Functor ComplexShape
open RingedSite
open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe ι u v w

namespace RingedSite.Localization.AtSimplicialSR



variable [UnivLE.{max ι u v, w}]
variable [UnivLE.{max u v, w}]
variable [UnivLE.{u, w}]

/- The underived direct-image/global-sections identification after forgetting scalars. -/

/- The canonical homotopy-level global-sections identification. -/

/- The iterated unit for derived direct image followed by global sections. -/

/- The iterated model is a right-derived functor. -/

/- The canonical Leray identification in the unbounded derived category. -/

/- The global-sections comparison is induced by the canonical derived adjunction unit. -/

/- The component formula for the canonical global-sections comparison. -/

end RingedSite.Localization.AtSimplicialSR
