/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Adjunction
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Composition
public import ReasLib.AlgebraicGeometry.GroupoidsOver.NaiveObstructionTheory
import Mathlib.Tactic.CrossRefAttribute

/-!
# Comparison maps along naive obstruction functoriality

The functoriality map `E_x ⟶ Res_A(E_y)` induces, after derived extension of
scalars to a commutative `B`-algebra `k`, a comparison `E_x ⊗_A^L k ⟶ E_y ⊗_B^L k` in
`D(ModuleCat k)` and its homology maps.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open DerivedCategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver.NaiveObstructionTheory

variable {S : Scheme.{u}} [IsLocallyNoetherian S]
variable {X : GroupoidsOver S} 

end AlgebraicGeometry.GroupoidsOver.NaiveObstructionTheory
