/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative scalar actions on principal localizations

The ring map `Localization.awayMap` induces explicit algebra and module actions
between principal localizations.  These actions remain named rather than global
instances because a relative action can conflict with a native action when the
source and target happen to coincide.
-/

@[expose] public section

universe u v w x

namespace Localization.Away.Relative

variable {R : Type u} [CommSemiring R]

variable {S : Type v} [CommSemiring S]

/-- The algebra action on a target principal localization induced by a ring map. -/
@[stacks 051T "relative principal-localization map algebra action"]
noncomputable abbrev mapAlgebra (f : R →+* S) (r : R) :
    Algebra (Localization.Away r) (Localization.Away (f r)) :=
  (Localization.awayMap f r).toAlgebra

/-- The relative algebra action on `S[(f r * s)⁻¹]` obtained by first inverting `r` in
`R` and then adjoining the image of `s`.  This is named support data rather than a global
instance: the same target can carry another ambient algebra action. -/
@[stacks 051T "relative principal-localization product action",
  stacks 077H "077H away-product support action"]
noncomputable abbrev mapMulAlgebra (f : R →+* S) (r : R) (s : S) :
    Algebra (Localization.Away r) (Localization.Away (f r * s)) :=
  ((IsLocalization.Away.awayToAwayRight (f r) s).comp
    (Localization.awayMap f r)).toAlgebra

variable {X : Type w} [AddCommMonoid X]

/-- The action of a source principal localization on any module over the target principal
localization, induced by the map of localizations. -/
@[stacks 051T "relative principal-localization map module action"]
noncomputable abbrev mapModule (f : R →+* S) (r : R)
    [Module (Localization.Away (f r)) X] :
    Module (Localization.Away r) X :=
  Module.compHom X (Localization.awayMap f r)

variable {M : Type w} [AddCommMonoid M] [Module S M]

variable [Algebra R S]

/-- The relative action of `R_r` on `S_f` induced by the ambient algebra map. -/
@[stacks 051T "relative principal-localization algebra action"]
noncomputable abbrev algebraMapAlgebra (r : R) :
    Algebra (Localization.Away r) (Localization.Away (algebraMap R S r)) :=
  mapAlgebra (algebraMap R S) r

/-- The relative action of `R_r` on `M_f` induced by the ambient algebra map. -/
@[stacks 051T "relative principal-localization module action"]
noncomputable abbrev algebraMapModule (r : R) :
    Module (Localization.Away r) (LocalizedModule.Away (algebraMap R S r) M) :=
  mapModule (X := LocalizedModule.Away (algebraMap R S r) M) (algebraMap R S) r

end Localization.Away.Relative
