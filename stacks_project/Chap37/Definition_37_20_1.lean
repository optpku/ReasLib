/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Normal
import StacksCheckRecall

open CategoryTheory
open AlgebraicGeometry

universe u

/- Definition 37.20.1 (1): a scheme morphism with locally Noetherian fibres is normal
at `x` exactly when it is flat at `x` and its residue-field fibre is geometrically
normal at the distinguished point `f.asFiber x`. -/
@[stacks 0390] #check (AlgebraicGeometry.Scheme.Hom.NormalAt :
  {X Y : Scheme.{u}} → (X ⟶ Y) → X → Prop)

/- Definition 37.20.1 (2): a scheme morphism with locally Noetherian fibres is normal
exactly when it is normal at every point of its source. -/
@[stacks 0390] #check (AlgebraicGeometry.Normal :
  {X Y : Scheme.{u}} → (X ⟶ Y) → Prop)

