/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections

/-!
# Global sections of integral schemes universally closed over a field

For a universally closed morphism from an integral scheme to the spectrum of a field, the
algebra of global sections is itself a field. `Scheme.Hom.globalSectionsField` equips this
algebra with the field structure supplied by Mathlib's result on universal closedness.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The global-sections algebra of an integral scheme universally closed over a field carries
its canonical field structure. -/
@[implicit_reducible]
noncomputable def globalSectionsField
    {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X] [UniversallyClosed f] :
    Field (globalSectionsAlg f) :=
  (AlgebraicGeometry.isField_of_universallyClosed k f).toField

end AlgebraicGeometry.Scheme.Hom
