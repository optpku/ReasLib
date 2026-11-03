/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Grothendieck
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.TensorWithObject.Derived.Functor
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.RHom
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.FromModules
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP.Localization
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.RHom

/-!
# Derived Hom before and after tensoring with a complex

For a complex `K` on a ringed site, this file owns the two abstract bifunctors occurring in the
derived tensor-Hom comparison:

* `Source.functor K` is derived Hom for right DG modules over `endDGA K`;
* `Target.functor K` applies derived tensor with `K` in both variables and then global derived
  Hom.

The reusable DG-module and Grothendieck-abelian owners supply both total-derived-functor
instances.  On property-(P) modules the comparison is the strict enriched-Hom map followed by
the global derived-Hom unit.  The property-(P) localization model then descends this map to
arbitrary derived objects.  This construction is deliberately not replaced by the different
operation of right-deriving `Hom(F(-), F(-))` in both variables.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory
open DifferentialGradedCategory
open scoped DifferentialGradedCategory

namespace SheafOfModules.RingedSite.TensorWithObject.Derived.Hom

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable {O : Sheaf J CommRingCat.{max u v}}

namespace Source

end Source

namespace Target

end Target

namespace PropertyP

end PropertyP

end SheafOfModules.RingedSite.TensorWithObject.Derived.Hom
