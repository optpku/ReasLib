/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteLocallyConstant.Forward
public import ReasLib.AlgebraicGeometry.Scheme.Unibranch

/-!
# Finite-type monodromy over arbitrary coefficient rings

The finite-neighborhood colimit carries a natural linear monodromy action.
For an irreducible geometrically unibranch scheme, its canonical germ map
identifies it with the geometric stalk of a finite-type locally constant sheaf.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} (Λ : Type (u + 1)) [Ring Λ]
variable [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [∀ U : X.Etale,
  HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)]
variable [IrreducibleSpace X] 
variable (xbar : GeometricPoint X)

namespace FiniteTypeMonodromy

end FiniteTypeMonodromy

end AlgebraicGeometry.Scheme
