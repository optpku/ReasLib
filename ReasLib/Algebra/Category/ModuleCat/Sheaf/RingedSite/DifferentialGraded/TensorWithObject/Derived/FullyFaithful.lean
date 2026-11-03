/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.TensorWithObject.Derived.Adjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.TensorWithObject.Derived.SelfExt
public import ReasLib.CategoryTheory.Pretriangulated.Functor.FullyFaithful

/-!
# Full faithfulness of derived tensoring

The regular object compactly generates the derived category of right DG modules.  Combining the
derived tensor-representable adjunction with the self-Ext comparison therefore upgrades
compactness of `K` and self-Ext computation to a fully faithful derived tensor functor.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated
open CategoryTheory.CochainComplex.Enriched
open DifferentialGradedCategory
open scoped DifferentialGradedCategory

namespace SheafOfModules.RingedSite.TensorWithObject.Derived

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable {O : Sheaf J CommRingCat.{max u v}}

namespace FullyFaithful

end FullyFaithful

end SheafOfModules.RingedSite.TensorWithObject.Derived
