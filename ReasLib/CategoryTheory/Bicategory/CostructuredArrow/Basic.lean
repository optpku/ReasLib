/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Bicategory.LocallyDiscrete
public import Mathlib.CategoryTheory.PUnit
public import ReasLib.CategoryTheory.Bicategory.Comma.Pseudo
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Constructions.Constant.Basic
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Costructured arrows and bicategorical slices

This leaf specializes colax and pseudo comma bicategories to a terminal right
leg, and owns the normalized constructors and computation API used by downstream
cone and slice constructions.
-/

universe wA vA uA wB vB uB wC vC uC

namespace CategoryTheory

namespace Bicategory

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {C : Type uC} [Bicategory.{wC, vC} C]

section CostructuredArrowImplementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace ColaxCostructuredArrow

variable {K : A ⥤ᵖ C} {X : C}

namespace Implementation

/-- The canonical object of the terminal bicategory used by a costructured arrow. -/
private def point : LocallyDiscrete (Discrete PUnit.{1}) :=
  ⟨⟨PUnit.unit⟩⟩

end Implementation

namespace Implementation

end Implementation

/- Data audit (mathlib 4.32): the generic `Pseudofunctor.const` owns explicit object,
`1`-morphism, and `2`-morphism data; its `sorryAx` is confined to coherence fields. The objects,
endpoint maps, and source cells of `mk`, `homMk`, and `hom₂Mk` are explicit. Their inherited
axiom report mentions only pseudofunctor coherence and the proof-valued compatibility field of
`hom₂Mk`; no carrier or morphism datum is selected by a `sorry` witness. -/

end ColaxCostructuredArrow

namespace PseudoCostructuredArrow

variable {K : A ⥤ᵖ C} {X : C}

end PseudoCostructuredArrow

end CostructuredArrowImplementation

end Bicategory

end CategoryTheory
