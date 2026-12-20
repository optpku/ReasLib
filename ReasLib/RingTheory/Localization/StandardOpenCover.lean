/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.RingTheory.Localization.BasicOpen
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Finite Principal-Open Covers

`PrimeSpectrum.StandardOpenCoverOf f` is the concrete finite family of
principal opens covering `D(f)`.  Its API supplies the induced localization
restriction maps and the equivalent spanning criterion.
-/

noncomputable section

universe u v w

namespace PrimeSpectrum

section

variable {R : Type u} [CommSemiring R]

/-- A standard open cover of `D(f)` is a family of principal opens whose
supremum is `D(f)`, together with its finite index type and the explicit
finiteness witness `U.finiteIndex` for a cover `U`. -/
@[stacks 01HT]
structure StandardOpenCoverOf (f : R) where
  /-- The finite index type of the covering family. -/
  index : Type v
  /-- The covering family has finitely many members. -/
  finiteIndex : Finite index
  /-- The element defining each principal open in the cover. -/
  generator : index → R
  /-- The associated principal opens cover `D(f)`. -/
  cover : basicOpen f = ⨆ i, basicOpen (generator i)

/-- The family of principal opens underlying a standard open cover. -/
@[stacks 01HT "standard-open cover family"]
def StandardOpenCoverOf.opens {f : R} (U : StandardOpenCoverOf f) :
    U.index → TopologicalSpace.Opens (PrimeSpectrum R) :=
  fun i ↦ basicOpen (U.generator i)

/-- The restriction `R`-algebra homomorphism between localizations attached to
a member of a standard open cover. -/
@[stacks 01HT "standard-open restriction algebra map"]
noncomputable abbrev StandardOpenCoverOf.restrictionAlgHom {f : R}
    (U : StandardOpenCoverOf f) (i : U.index) :
    Localization.Away f →ₐ[R] Localization.Away (U.generator i) :=
  awayToAwayAlgHom f (U.generator i)
    (U.cover ▸ le_iSup (fun j ↦ basicOpen (U.generator j)) i)

/-- The restriction homomorphism between localizations attached to a member of
a standard open cover. -/
@[stacks 01HT "standard-open restriction ring map"]
noncomputable abbrev StandardOpenCoverOf.restrictionRingHom {f : R}
    (U : StandardOpenCoverOf f) (i : U.index) :
    Localization.Away f →+* Localization.Away (U.generator i) :=
  (U.restrictionAlgHom i).toRingHom

section ModuleMap

/-- The restriction map between localized modules attached to a member of a
standard open cover. -/
@[stacks 01HT "standard-open restriction module map"]
noncomputable abbrev StandardOpenCoverOf.restrictionModuleMap {f : R}
    (U : StandardOpenCoverOf f) (M : Type*) [AddCommMonoid M] [Module R M]
    (i : U.index) :
    LocalizedModule.Away f M →ₛₗ[U.restrictionRingHom i]
      LocalizedModule.Away (U.generator i) M :=
  awayToAwayModuleMap M f (U.generator i)
    (U.cover ▸ le_iSup (fun j ↦ basicOpen (U.generator j)) i)

end ModuleMap

/-- A standard open cover of `Spec(R)` is a standard open cover of `D(1)`;
for a cover `U`, its index type is `U.index` and its explicit finiteness
witness is `U.finiteIndex`. -/
@[stacks 01HT]
abbrev StandardOpenCover : Type _ := StandardOpenCoverOf (1 : R)

end

end PrimeSpectrum
