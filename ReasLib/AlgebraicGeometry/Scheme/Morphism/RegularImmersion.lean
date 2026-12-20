/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Regularity
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject

/-!
# Regular immersions of schemes

This leaf defines regularity conditions on closed immersions and immersions of
schemes through the reusable ideal-sheaf regularity API on ringed spaces.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry

section IdealSheafRegularity

variable {X : Scheme.{u}}

/-- The scheme specialization of regular ideal-sheaf regularity. -/
abbrev IsRegularIdealSheaf (I : Scheme.IdealSubobject X) : Prop :=
  RingedSpace.IsRegularIdealSheaf I

end IdealSheafRegularity

section ClosedImmersionRegularity

variable {X Z : Scheme.{u}}

/-- A closed immersion is regular when its canonical ideal sheaf is regular. -/
class IsRegularClosedImmersion (i : Z ⟶ X) : Prop extends IsClosedImmersion i where
  /-- The canonical ideal sheaf of the closed immersion is regular. -/
  idealSheaf_isRegular : IsRegularIdealSheaf i.kernelIdealSubobject

/-- The closedness and regular-ideal-sheaf conditions defining a regular closed immersion. -/
theorem isRegularClosedImmersion_iff (i : Z ⟶ X) :
    IsRegularClosedImmersion i ↔
      IsClosedImmersion i ∧ IsRegularIdealSheaf i.kernelIdealSubobject := by
  constructor
  · intro h
    exact ⟨h.toIsClosedImmersion, h.idealSheaf_isRegular⟩
  · rintro ⟨hi, hI⟩
    letI : IsClosedImmersion i := hi
    exact ⟨hI⟩

/-- A regular closed immersion exposes its closedness and regular ideal-sheaf conditions. -/
theorem IsRegularClosedImmersion.source_spec
    {i : Z ⟶ X} (h : IsRegularClosedImmersion i) :
    IsClosedImmersion i ∧ IsRegularIdealSheaf i.kernelIdealSubobject := by
  exact ⟨h.toIsClosedImmersion, h.idealSheaf_isRegular⟩

end ClosedImmersionRegularity

section ClosedImmersionCompanions

variable {X Z : Scheme.{u}} (i : Z ⟶ X)

/-- A regular closed immersion supplies a regularity instance for its canonical ideal sheaf. -/
instance instIsRegularIdealSheafClosedImmersionIdealSubobject
    [h : IsRegularClosedImmersion i] :
    IsRegularIdealSheaf i.kernelIdealSubobject := by
  exact h.idealSheaf_isRegular

end ClosedImmersionCompanions

section ImmersionRegularity

variable {X Z : Scheme.{u}}

/-- An immersion is regular when, after shrinking the target to an open subscheme, it becomes
a regular closed immersion. -/
@[stacks 063J]
class IsRegularImmersion (i : Z ⟶ X) : Prop extends IsImmersion i where
  /-- A regular immersion has a regular closed-immersion presentation over an open subscheme. -/
  exists_isRegularClosedImmersion :
    ∃ U : X.Opens, ∃ j : Z ⟶ U.toScheme, IsRegularClosedImmersion j ∧ j ≫ U.ι = i

/-- The immersion and local regular-closed-immersion conditions defining a regular immersion. -/
theorem isRegularImmersion_iff (i : Z ⟶ X) :
    IsRegularImmersion i ↔
      IsImmersion i ∧
        ∃ U : X.Opens, ∃ j : Z ⟶ U.toScheme, IsRegularClosedImmersion j ∧ j ≫ U.ι = i := by
  constructor
  · intro h
    exact ⟨h.toIsImmersion, h.exists_isRegularClosedImmersion⟩
  · rintro ⟨hi, hrest⟩
    letI : IsImmersion i := hi
    exact ⟨hrest⟩

/-- A regular immersion exposes its immersion condition and local regular closed presentation. -/
theorem IsRegularImmersion.source_spec
    {i : Z ⟶ X} (h : IsRegularImmersion i) :
    IsImmersion i ∧
      ∃ U : X.Opens, ∃ j : Z ⟶ U.toScheme, IsRegularClosedImmersion j ∧ j ≫ U.ι = i := by
  exact ⟨h.toIsImmersion, h.exists_isRegularClosedImmersion⟩

end ImmersionRegularity

section ImmersionCompanions

variable {X Z : Scheme.{u}} (i : Z ⟶ X)

/-- A regular immersion has a regular closed-immersion presentation over an open subscheme. -/
theorem exists_restrict_isRegularClosedImmersion [h : IsRegularImmersion i] :
    ∃ U : X.Opens, ∃ j : Z ⟶ U.toScheme, IsRegularClosedImmersion j ∧ j ≫ U.ι = i := by
  exact h.exists_isRegularClosedImmersion

end ImmersionCompanions

end AlgebraicGeometry
