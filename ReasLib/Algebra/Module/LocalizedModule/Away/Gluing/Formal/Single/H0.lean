/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.Formal.Single
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
import Mathlib.Tactic.CrossRefAttribute

/-!
# Degree-zero data for single-principal-open formal gluing

The single pullback object has a canonical Cech differential.  This leaf owns
its concrete localized-side map, kernel module, and kernel short complex; the
surjectivity/exactness theorem is intentionally a separate propositional
bridge.

@stack 0BP3
@stack 0BP4
@stack 0BP5
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open LocalizedModule (Away mkLinearMap equivTensorProduct)
open scoped CategoricalPullback TensorProduct

universe u

noncomputable section

namespace LocalizedModule.Away.FormalGluing.Single

variable {R S : Type u} [CommRing R] [CommRing S]

/-- The single-element module pullback target for `φ` and `f`. -/
@[stacks 0BP3 "single-principal-open module pullback"]
abbrev Pullback (φ : R →+* S) (f : R) :=
  CategoricalPullback
    (ModuleCat.extendScalars (algebraMap S (Localization.Away (φ f))))
    (ModuleCat.extendScalars (Localization.awayMap φ f))

/-- The target-ring localization of the global component of a pullback datum. -/
noncomputable abbrev localizedGlobal (φ : R →+* S) (f : R)
    (X : Pullback φ f) : ModuleCat (Localization.Away (φ f)) :=
  ModuleCat.of (Localization.Away (φ f))
    (Away (φ f) X.fst)

/- The actions below are canonical consequences of the displayed ring maps.  They
are owned here so chapter specializations do not rebuild proof-local `letI`s. -/
/-- The global component carries its canonical `R`-module structure. -/
@[stacks 0BP3 "base-ring action on the global gluing component"]
instance globalModule (φ : R →+* S) (f : R) (X : Pullback φ f) :
    Module R ↑X.fst :=
  Module.compHom _ φ

/-- The localized component carries the `R`-action induced by `Localization.Away f`. -/
@[stacks 0BP3 "base-ring action on the localized gluing component"]
instance localModule (φ : R →+* S) (f : R) (X : Pullback φ f) :
    Module R ↑X.snd :=
  Module.compHom _ (algebraMap R (Localization.Away f))

/-- The localized component has the canonical `R`-`Localization.Away f` scalar tower. -/
@[stacks 0BP3 "scalar tower on the localized gluing component"]
instance localTower (φ : R →+* S) (f : R) (X : Pullback φ f) :
    IsScalarTower R (Localization.Away f) ↑X.snd :=
  IsScalarTower.of_compHom R (Localization.Away f) ↑X.snd

/-- The overlap localization has its canonical algebra over `Localization.Away f`. -/
@[stacks 0BP3 "algebra structure on the overlap localization"]
instance overlapAlgebra (φ : R →+* S) (f : R) :
    Algebra (Localization.Away f) (Localization.Away (φ f)) :=
  (Localization.awayMap φ f).toAlgebra

/-- The localized global component carries the canonical base-ring action. -/
@[stacks 0BP3 "base-ring action on the localized global component"]
instance localizedGlobalModule (φ : R →+* S) (f : R) (X : Pullback φ f) :
    Module R (Away (φ f) ↑X.fst) :=
  Module.compHom _ (baseToOverlap φ f)

/-- The global component viewed as an `R`-module. -/
abbrev global (φ : R →+* S) (f : R) (X : Pullback φ f) : ModuleCat R :=
  ModuleCat.of R ↑X.fst

/-- The localized component viewed as an `R`-module. -/
abbrev localModuleCat (φ : R →+* S) (f : R) (X : Pullback φ f) : ModuleCat R :=
  ModuleCat.of R ↑X.snd

/-- The localized global component viewed as an `R`-module. -/
abbrev localizedGlobalR (φ : R →+* S) (f : R) (X : Pullback φ f) : ModuleCat R :=
  ModuleCat.of R (Away (φ f) ↑X.fst)

/-- The scalar tower on the restricted copy of the overlap ring. -/
@[stacks 0BP3 "scalar tower on the restricted overlap ring"]
instance overlapSelfIsScalarTower (φ : R →+* S) (f : R) :
    IsScalarTower S (Localization.Away (φ f))
      ↑((ModuleCat.restrictScalars
        (algebraMap S (Localization.Away (φ f)))).obj
          (ModuleCat.of (Localization.Away (φ f)) (Localization.Away (φ f)))) :=
  IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)

/-- The scalar tower on the restricted copy of the overlap ring along
`Localization.awayMap φ f`. -/
@[stacks 0BP3 "source-localized scalar tower on the overlap ring"]
instance sideOverlapSelfIsScalarTower (φ : R →+* S) (f : R) :
    IsScalarTower (Localization.Away f) (Localization.Away (φ f))
      ↑((ModuleCat.restrictScalars (Localization.awayMap φ f)).obj
          (ModuleCat.of (Localization.Away (φ f)) (Localization.Away (φ f)))) :=
  IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)

/-- The canonical scalar normalization from the restricted overlap copy to
the literal overlap ring. -/
noncomputable def overlapSelfEquiv (φ : R →+* S) (f : R) :
    ↑((ModuleCat.restrictScalars
      (algebraMap S (Localization.Away (φ f)))).obj
        (ModuleCat.of (Localization.Away (φ f)) (Localization.Away (φ f)))) ≃ₗ[
          Localization.Away (φ f)] Localization.Away (φ f) :=
  { __ := AddEquiv.refl _
    map_smul' := fun _ _ ↦ rfl }

/-- The scalar normalization along the source-to-overlap localization map. -/
noncomputable def sideOverlapSelfEquiv (φ : R →+* S) (f : R) :
    ↑((ModuleCat.restrictScalars (Localization.awayMap φ f)).obj
      (ModuleCat.of (Localization.Away (φ f)) (Localization.Away (φ f)))) ≃ₗ[
        Localization.Away (φ f)] Localization.Away (φ f) :=
  { __ := AddEquiv.refl _
    map_smul' := fun _ _ ↦ rfl }

/-- The canonical tensor presentation of the global component over the overlap. -/
noncomputable def extendToOverlapIso (φ : R →+* S) (f : R)
    (X : Pullback φ f) :
    (ModuleCat.extendScalars (algebraMap S (Localization.Away (φ f)))).obj X.fst ≅
      ModuleCat.of (Localization.Away (φ f))
        (Localization.Away (φ f) ⊗[S] X.fst) :=
  (TensorProduct.AlgebraTensorModule.congr
    (overlapSelfEquiv φ f)
    (LinearEquiv.refl S ↑X.fst)).toModuleIso

/-- The overlap tensor-to-localization comparison. -/
noncomputable abbrev overlapTensorToAway (φ : R →+* S) (f : R)
    (X : Pullback φ f) :
    Localization.Away (φ f) ⊗[S] ↑X.fst →ₗ[Localization.Away (φ f)]
      Away (φ f) ↑X.fst :=
  (equivTensorProduct (Submonoid.powers (φ f)) ↑X.fst).symm

/- The localization map is S-linear by construction; the following two laws
record its explicit R-linear view against `baseToOverlap`. -/

/-- The image of the global component in the localized global module. -/
@[stacks 0BP4 "single-principal-open localized base range"]
abbrev localizedBaseRange (φ : R →+* S) (f : R) (X : Pullback φ f) :
    Submodule S (Away (φ f) ↑X.fst) :=
  LinearMap.range (mkLinearMap (Submonoid.powers (φ f)) ↑X.fst)

namespace BaseChange

variable [Algebra R S]

/-- The algebra-specialized pullback for base-changing the mod-torsion sequence. -/
abbrev Pullback (f : R) :=
  @LocalizedModule.Away.FormalGluing.Single.Pullback R S _ _
    (algebraMap R S) f

/-- The quotient map `(X.fst)_f → (X.fst)_f/X.fst`. -/
@[stacks 0BP5 "base-changed mod-torsion right map"]
noncomputable abbrev rightMap (f : R) (X : Pullback (R := R) (S := S) f) :
    Away (algebraMap R S f) ↑X.fst →ₗ[S]
      (Away (algebraMap R S f) ↑X.fst) ⧸
        localizedBaseRange (R := R) (S := S) (algebraMap R S) f X :=
  (localizedBaseRange (R := R) (S := S) (algebraMap R S) f X).mkQ

end BaseChange

end LocalizedModule.Away.FormalGluing.Single
