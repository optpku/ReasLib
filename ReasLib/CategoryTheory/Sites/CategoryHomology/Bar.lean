/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bar category homology

This leaf owns the explicit composable-arrow bar construction and its functorial maps.  It is
independent of projective resolutions and derived categories; the comparison with derived-colimit
homology lives in `CategoryHomology.Computation`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u v u' v' u'' v'' w

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace CategoryHomology

section Basic

variable [UnivLE.{max u v, w}]

/-- The map from the terminal object of the image chain to the terminal object of a chain. -/
@[stacks 08PG "terminal map of composable-arrow chains"]
abbrev terminalMap (C : Type u) [Category.{v} C] {Δ Δ' : SimplexCategoryᵒᵖ}
    (f : Δ ⟶ Δ') (x : ComposableArrows C Δ.unop.len) :
    ((nerve C).map f x).right ⟶ x.right :=
  x.map (homOfLE (Fin.le_last _))

end Basic

section Functoriality

variable {C' : Type u'} [Category.{v'} C']
variable [UnivLE.{max u v, w}] [UnivLE.{max u' v', w}]

/-- The image of a composable chain under a functor. -/
abbrev mappedChain (u : C' ⥤ C)
    {Δ : SimplexCategoryᵒᵖ} (x : ComposableArrows C' Δ.unop.len) :
    ComposableArrows C Δ.unop.len :=
  (u.mapComposableArrows Δ.unop.len).obj x

end Functoriality

namespace Bar

section Basic

variable [UnivLE.{max u v, w}]

end Basic

section Functoriality

variable {C' : Type u'} [Category.{v'} C']
variable [UnivLE.{max u v, w}] [UnivLE.{max u' v', w}]

end Functoriality

section Laws

variable [UnivLE.{max u v, w}]

variable {C' : Type u'} [Category.{v'} C']
variable {C'' : Type u''} [Category.{v''} C'']
variable [UnivLE.{max u' v', w}] [UnivLE.{max u'' v'', w}]

end Laws

section Coefficients

variable [UnivLE.{max u v, w}]

end Coefficients

end Bar

end CategoryHomology

end CategoryTheory
