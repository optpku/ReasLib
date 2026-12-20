/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat.Over
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Pushout.Gluing
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Adjunction

/-!
# Flat schemes and pushout gluing

Pushout gluing restricts to an adjoint equivalence between schemes flat over
the pushout and compatible gluing triples whose two components are flat.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Pushout.Gluing

variable {X X' Y : Scheme.{u}}
variable (i : X ⟶ X') (f : X ⟶ Y) [IsThickening i] [IsAffineHom f]

namespace Flat

/-- The object property of a compatible gluing triple whose two components are flat. -/
def tripleProperty :
    ObjectProperty (CategoricalPullback (Over.pullback f) (Over.pullback i)) :=
  fun P ↦ AlgebraicGeometry.Flat P.fst.hom ∧ AlgebraicGeometry.Flat P.snd.hom

/-- The category of compatible gluing triples with both components flat. -/
abbrev Triple := (tripleProperty i f).FullSubcategory

/-- The first component of a componentwise-flat gluing triple is flat. -/
theorem instFstFlat (P : Triple i f) : Flat ((P.obj.fst).hom) :=
  P.property.1

/-- The second component of a componentwise-flat gluing triple is flat. -/
theorem instSndFlat (P : Triple i f) : Flat ((P.obj.snd).hom) :=
  P.property.2

end Flat

end AlgebraicGeometry.Scheme.Pushout.Gluing
