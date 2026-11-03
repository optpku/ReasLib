/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Quotient
public import ReasLib.CategoryTheory.Sites.LocalIsoDescent
import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 0B8S

# The quotient by the kernel of a locally surjective ring-sheaf morphism

A morphism of sheaves of commutative rings induces a canonical map from the quotient by its
kernel.  This map is an isomorphism when the original morphism is locally surjective.  Local
surjectivity is essential here: a categorical epimorphism of commutative rings need not be a
surjective ring homomorphism.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.KernelIdeal

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {A Q : Sheaf J CommRingCat.{w}}
variable [HasWeakSheafify J CommRingCat.{w}]

section LocalComparison

end LocalComparison

end SheafOfModules.RingedSite.KernelIdeal
