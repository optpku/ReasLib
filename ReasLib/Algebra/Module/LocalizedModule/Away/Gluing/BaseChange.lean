/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Module.LocalizedModule.Away.BaseChange
public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.Hom
public import ReasLib.Algebra.Module.LocalizedModule.Away.Iterated.Equiv
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Base Change of Principal-Open Module Gluing Data

This leaf extends every local module along the base-changed principal-open
map and transports its pairwise overlap isomorphisms to the literal target
products `φ (f i) * φ (f j)`.

@stack 00EK
@stack 05EQ
-/

@[expose] public section

open CategoryTheory
open scoped ModuleCat.Algebra

universe u v w

noncomputable section

namespace LocalizedModule.Away

variable {R S : Type u} [CommRing R] [CommRing S]
variable {ι : Type w} {f : ι → R}

namespace PreGluing

variable (data : PreGluing f)

/-- Extend the underlying `R`-module of the `i`-th local piece along a ring
map `φ : R →+* S`. -/
@[stacks 05EQ "principal-open pregluing underlying base change"]
noncomputable abbrev baseChangeUnderlying (φ : R →+* S) (i : ι) :
    ModuleCat.{max u v} S :=
  (ModuleCat.extendScalars φ).obj (ModuleCat.of R (data.localModule i))

/-- The `i`-th local piece after base change, localized on the target
principal open `D(φ (f i))`. -/
@[stacks 00EK "principal-open pregluing base-changed local piece",
  stacks 05EQ "principal-open pregluing base-changed local piece"]
noncomputable def baseChangeLocalModule (φ : R →+* S) (i : ι) :
    ModuleCat.{max u v} (Localization.Away (φ (f i))) :=
  ModuleCat.of (Localization.Away (φ (f i)))
    (LocalizedModule.Away (φ (f i)) (data.baseChangeUnderlying φ i))

/-- The `S`-module obtained by restricting scalars on the bundled
base-changed local piece.  Naming this view isolates the scalar-action choice
made by `ModuleCat.Algebra`. -/
@[stacks 05EQ "base-changed local piece restricted scalar view"]
noncomputable abbrev baseChangeLocalModuleRestrict (φ : R →+* S) (i : ι) :
    ModuleCat.{max u v} S :=
  ModuleCat.of S (data.baseChangeLocalModule φ i)

/-- The direct canonical `S`-module structure on the localized carrier of a
base-changed local piece. -/
@[stacks 05EQ "base-changed local piece direct scalar view"]
noncomputable abbrev baseChangeLocalModuleDirect (φ : R →+* S) (i : ι) :
    ModuleCat.{max u v} S :=
  ModuleCat.of S
    (LocalizedModule.Away (φ (f i)) (data.baseChangeUnderlying φ i))

/-- The restricted and direct `S`-module structures on a base-changed local
piece define the same bundled module. -/
@[stacks 05EQ "base-changed local piece scalar-action compatibility"]
theorem baseChangeLocalModuleRestrict_eq_direct (φ : R →+* S) (i : ι) :
    data.baseChangeLocalModuleRestrict φ i =
      data.baseChangeLocalModuleDirect φ i := by
  have hm : (data.baseChangeLocalModuleRestrict φ i).isModule =
      (data.baseChangeLocalModuleDirect φ i).isModule := by
    apply Module.ext'
    intro s x
    change algebraMap S (Localization.Away (φ (f i))) s •
      (show LocalizedModule.Away (φ (f i)) (data.baseChangeUnderlying φ i) from x) =
      s • (show LocalizedModule.Away (φ (f i)) (data.baseChangeUnderlying φ i) from x)
    exact IsScalarTower.algebraMap_smul (Localization.Away (φ (f i))) s
      (show LocalizedModule.Away (φ (f i)) (data.baseChangeUnderlying φ i) from x)
  exact congrArg (fun m => @ModuleCat.of S _
    (LocalizedModule.Away (φ (f i)) (data.baseChangeUnderlying φ i)) _ m) hm

/-- The canonical `S`-linear equivalence between the restricted and direct
scalar views of a base-changed local piece. -/
@[stacks 05EQ "base-changed local piece scalar comparison"]
noncomputable def baseChangeLocalModuleEquiv (φ : R →+* S) (i : ι) :
    data.baseChangeLocalModuleRestrict φ i ≃ₗ[S]
      data.baseChangeLocalModuleDirect φ i :=
  (eqToIso (data.baseChangeLocalModuleRestrict_eq_direct φ i)).toLinearEquiv

/-- Localizing an already localized local piece once more at its defining
denominator canonically recovers that local piece. -/
@[stacks 00EK "principal-open local-piece idempotent localization"]
noncomputable def localModuleIdIso (i : ι) :
    ModuleCat.of (Localization.Away (f i))
        (LocalizedModule.Away (f i) (data.localModule i)) ≅
      data.localModule i :=
  ((LocalizedModule.Away.idLinearEquiv (f i)).extendScalarsOfIsLocalization
    (Submonoid.powers (f i)) (Localization.Away (f i))).toModuleIso

/-- The overlap module of a base-changed local piece, with the restricted
`S`-module action fixed to the canonical `ModuleCat.Algebra` action. -/
@[stacks 00EK "principal-open base-changed overlap module",
  stacks 05EQ "principal-open base-changed overlap module"]
noncomputable def baseChangeOverlapModule (φ : R →+* S) (i : ι) (d : S) :
    ModuleCat.{max u v} (Localization.Away d) :=
  ModuleCat.of (Localization.Away d)
    (LocalizedModule.Away d (data.baseChangeLocalModule φ i))

end PreGluing

namespace Gluing

variable (glue : Gluing f)

end Gluing

end LocalizedModule.Away
