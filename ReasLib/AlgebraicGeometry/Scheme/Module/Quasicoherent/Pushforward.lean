/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pushforward.Coherence
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Additive
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Composition
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Composition.Coherence
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Identity
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Quasi-coherence of pushforwards
-/

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.QCoh

variable {X S : Scheme.{u}}

/-- The object-property premise that a scheme morphism preserves quasi-coherent modules. -/
@[stacks 01LC "quasi-coherent pushforward preservation premise"]
abbrev preservesQuasiCoherent (f : X ⟶ S) : Prop :=
  quasiCoherentModuleProperty X ≤
    (quasiCoherentModuleProperty S).inverseImage (Scheme.Modules.pushforward f)

/-- Restrict scheme-theoretic module pushforward to quasi-coherent modules from a
map between the corresponding object properties. -/
@[stacks 01LC "pushforward restricted to quasi-coherent modules"]
noncomputable def pushforwardOf
    (f : X ⟶ S)
    (hpush : preservesQuasiCoherent f) :
    QCoh X ⥤ QCoh S :=
  FullSubcategory.restrict (Scheme.Modules.pushforward f) hpush

/-- Restricting module pushforward to quasi-coherent modules preserves additivity. -/
@[stacks 01LC "additivity of restricted quasicoherent pushforward", instance]
instance pushforwardOf.additive
    (f : X ⟶ S) (hpush : preservesQuasiCoherent f) :
    (pushforwardOf f hpush).Additive where
  map_add := by
    intro F G phi psi
    apply ObjectProperty.hom_ext
    exact (Scheme.Modules.pushforward f).map_add

namespace pushforwardOf

/-- Forgetting quasi-coherence after `pushforwardOf` recovers ordinary module
pushforward. -/
@[stacks 01LC "pushforward restriction inclusion comparison"]
noncomputable def inclusionIso
    (f : X ⟶ S)
    (hpush : preservesQuasiCoherent f) :
    pushforwardOf f hpush ⋙ inclusion S ≅
      inclusion X ⋙ Scheme.Modules.pushforward f :=
  FullSubcategory.restrict.compιIso (Scheme.Modules.pushforward f) hpush

end pushforwardOf

namespace pushforward

end pushforward

namespace pushforward

end pushforward

namespace pushforward.idIso

end pushforward.idIso

namespace pushforward.congrIso

end pushforward.congrIso

namespace pushforward.compIso

end pushforward.compIso

namespace pushforward.inclusionIso

end pushforward.inclusionIso

end AlgebraicGeometry.Scheme.QCoh

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}}

namespace pushforward

end pushforward

end AlgebraicGeometry.Scheme.Modules
