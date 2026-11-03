/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Sheaf.ExtensionByInitial
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.OpenSubsetExtensionByInitial
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.OpenSubsetExtensionByInitial
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk
import StacksCheckRecall

@[expose] public section

-- Declarations for this item will be appended below by the statement pipeline.

open CategoryTheory TopCat TopologicalSpace
open CategoryTheory.Limits

noncomputable section

universe u v

/-
The project dependency provides the concrete presheaf, sheaf, and module-valued extension
functors. The abelian clauses are their `AddCommGrpCat` specializations, while the general and
module clauses use those owners directly. Keeping this item as tagged recalls avoids a second
wrapper layer and exposes the same functors reused by the subsequent section results.
-/

section

variable {X : TopCat.{u}}

section AbelianExtensionByZero

variable (U : Opens X)

/- Definition 6.31.5 (1), source-facing specialization: for an abelian presheaf `ℱ` on `U`,
extension by zero is the `AddCommGrpCat` specialization `jₚ! U` of the canonical presheaf owner
`TopCat.Presheaf.ExtensionByInitial.functor`. -/

variable [HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]

/- Definition 6.31.5 (2), source-facing specialization: for an abelian sheaf `ℱ` on `U`,
extension by zero is the `AddCommGrpCat` specialization `j! U` of the canonical sheaf owner
`TopCat.Sheaf.ExtensionByInitial.functor`. -/

end AbelianExtensionByZero

section PresheafExtensionByInitial

variable {C : Type v} [Category.{v} C] [HasInitial C]
variable (U : Opens X)

/- Definition 6.31.5 (3): for a category `C` with an initial object, extension by the initial
object along `U ↪ X` is the canonical presheaf functor
`TopCat.Presheaf.ExtensionByInitial.functor U`. -/

end PresheafExtensionByInitial

section SheafExtensionByInitial

variable {C : Type v} [Category.{v} C] [HasInitial C]
variable [HasWeakSheafify (Opens.grothendieckTopology X) C]
variable (U : Opens X)

/- Definition 6.31.5 (4): for sheaves valued in a category with an initial object and
sheafification, extension by the initial object along `U ↪ X` is the canonical sheaf functor
`TopCat.Sheaf.ExtensionByInitial.functor U`. -/

end SheafExtensionByInitial

section ModulePresheafExtensionByZero

variable (U : Opens X)
variable (𝒪 : X.Presheaf CommRingCat.{u})

/- The generic owner also supports modules over possibly noncommutative ring presheaves. -/

/- Definition 6.31.5 (5): under the Stacks convention that rings are commutative with `1`,
extension by zero sends presheaves of `𝒪|_U`-modules to presheaves of `𝒪`-modules. -/

end ModulePresheafExtensionByZero

section ModuleSheafExtensionByZero

variable (U : Opens X)
variable (𝒪 : X.Sheaf CommRingCat.{u})

/- The generic owner also supports modules over possibly noncommutative ring sheaves. -/

/- Definition 6.31.5 (6): under the Stacks convention that rings are commutative with `1`,
extension by zero sends sheaves of `𝒪|_U`-modules to sheaves of `𝒪`-modules. -/

end ModuleSheafExtensionByZero

end
