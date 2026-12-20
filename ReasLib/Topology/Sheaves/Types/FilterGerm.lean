/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.Sheaves.Types.Stalks
public import Mathlib.Order.Filter.Germ.Basic

/-!
# Filter germs of function sheaves

This module relates stalks of sheaves of dependent functions to germs along an arbitrary filter.
The construction is expressed for a convergent map into a topological space and a map from its
fibres to a fixed target type. The constant-family specialization provides the usual map from a
function stalk to eventual values, while the filter-level infinitude result records the standard
tail quotient fact independently of any topological example.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Filter

noncomputable section

universe u v

namespace TopCat

namespace DependentFunctionStalk

variable {X : TopCat.{max u v}} {x : X}
variable {ι : Type v} {A : X → Type (max u v)} {B : Type (max u v)}

/-- Sends a dependent function on a neighborhood of `x` to its values along `f`, viewed as a
`Filter.Germ l B`; outside the neighborhood it uses the value at `x`. -/
def germLeg (toTarget : ∀ y : X, A y → B) (f : ι → X) (l : Filter ι)
    (U : (OpenNhds x)ᵒᵖ) :
    (((OpenNhds.inclusion x).op ⋙ (X.sheafToTypes A).presheaf).obj U) ⟶ Filter.Germ l B :=
  ↾fun s ↦
    ((fun i ↦ @dite B (f i ∈ (unop U).1) (Classical.propDecidable _)
      (fun hi ↦ toTarget (f i) (s ⟨f i, hi⟩))
      (fun _ ↦ toTarget x (s ⟨x, (unop U).2⟩))) : Filter.Germ l B)

end DependentFunctionStalk

namespace FunctionStalk

variable {X : TopCat.{max u v}} {x : X} {ι : Type v}

end FunctionStalk

namespace FunctionStalk

variable {X : TopCat.{u}} {x : X}

end FunctionStalk

end TopCat

namespace Filter.Germ

end Filter.Germ
