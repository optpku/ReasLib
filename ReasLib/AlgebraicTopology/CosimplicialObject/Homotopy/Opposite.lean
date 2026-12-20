/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.CosimplicialObject.Homotopy.Equiv
public import ReasLib.AlgebraicTopology.SimplicialObject.HomotopyEquiv
public import ReasLib.AlgebraicTopology.SimplicialSet.DeltaOne.Endpoint
public import ReasLib.AlgebraicTopology.SimplicialSet.StdSimplexOne
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 019X

# Opposite simplicial presentation of cosimplicial homotopy

This module compares the product-free `Δ[1]` presentation of cosimplicial homotopy with
the combinatorial simplicial homotopy of opposite simplicial objects.  It intentionally owns
only this variance bridge; Čech-conerve and cochain-complex applications belong in their own
modules.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

universe u v u' v'

namespace CategoryTheory.CosimplicialObject

variable {C : Type u} [Category.{v} C]
variable {D : Type u'} [Category.{v'} D]
variable {U V : CosimplicialObject C} {a b : U ⟶ V}

namespace DeltaOneHomotopy

namespace opposite

/-- The `i`th simplicial-homotopy component induced by a product-free `Δ[1]`-homotopy. -/
@[stacks 019X "opposite homotopy component"]
def component (H : DeltaOneHomotopy a b) {n : ℕ} (i : Fin (n + 1)) :=
  (H.hom (SSet.stdSimplex.objMk₁ i.succ.castSucc) ≫ V.map (SimplexCategory.σ i)).op

namespace component

namespace face

end face

namespace degeneracy

end degeneracy

end component

/-- The degreewise cosimplicial component reconstructed from an arbitrary simplicial homotopy
valued in an opposite category. -/
@[stacks 019X "reconstructed opposite homotopy component"]
noncomputable def unopComponent
    {X' Y' : SimplicialObject Cᵒᵖ} {f g : X' ⟶ Y'}
    (H : SimplicialObject.Homotopy f g)
    {n : SimplexCategory} (i : (Δ[1] : SSet.{0}).obj (op n)) :
    Y'.unop.obj n ⟶ X'.unop.obj n :=
  match n with
  | .mk 0 =>
      SSet.stdSimplex.objMk₁Cases
        ((NatTrans.unop f).app ⦋0⦌) ((NatTrans.unop g).app ⦋0⦌)
        (fun j : Fin 0 ↦ Fin.elim0 j) i
  | .mk (m + 1) =>
      SSet.stdSimplex.objMk₁Cases
        ((NatTrans.unop f).app ⦋m + 1⦌) ((NatTrans.unop g).app ⦋m + 1⦌)
        (fun l ↦ (H.h l).unop ≫ CosimplicialObject.δ X'.unop l.castSucc) i

namespace unopComponent

end unopComponent

namespace equiv

end equiv

end opposite

end DeltaOneHomotopy

namespace DeltaOneHomotopic

end DeltaOneHomotopic

namespace HomotopyEquiv

namespace opposite

namespace equiv

end equiv

end opposite

end HomotopyEquiv

end CategoryTheory.CosimplicialObject

namespace CategoryTheory.SimplicialObject

variable {C : Type u} [Category.{v} C]
variable {D : Type u'} [Category.{v'} D]
variable {X Y : SimplicialObject D} {f g : X ⟶ Y}

namespace Homotopy

variable {X' Y' : SimplicialObject Cᵒᵖ} {a b : X' ⟶ Y'}

end Homotopy

namespace Homotopic

variable {U' V' : CosimplicialObject C} {a b : U' ⟶ V'}

end Homotopic

end CategoryTheory.SimplicialObject
