/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import stacks_project.Chap10.Lemma_10_24_1
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Restrict
public import ReasLib.Algebra.Module.LocalizedModule.Away.Iterated.Equiv
public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.Hom
public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.Local
public import ReasLib.Algebra.Module.LocalizedModule.Pi

/-!
@stack 00EK
@stack 00EQ
# Source view of principal-open module gluing

The concrete `AwayModuleGlueing` presentation remains source-facing.  Its
`toGluing` view and local-recovery bridge below point to the generalized
`LocalizedModule.Away.Gluing` owner without moving chapter-specific kernel
comparisons or triple-product normal forms into the shared library.

The historical names `awayLocalizationCompatibilityMap`, `awayEqLinearEquiv`,
`awayMulLinearEquiv`, and `iteratedLocalizedModuleMkLinearMap` are owned by
Lemma 10.24.1 and imported here.  This preserves the downstream ABI without
creating a second set of root declarations when the chapter aggregate imports
both source items.

Likewise, the historical name `awayLocalizeLinearEquiv` is now a direct alias
of `LocalizedModule.Away.mapEquiv`; only its source-facing generator formulas
remain as compatibility lemmas.

The remaining source compatibility names do not introduce parallel data:
`localModuleAwayEquiv` is the canonical
`LocalizedModule.Away.idLinearEquiv` for the local piece.  The middle and
target product comparisons likewise use the canonical finite-product owner
`LocalizedModule.piLinearEquiv` before applying the source overlap transports.

The named law lemmas used to assemble public structures also remain public:
Lean does not allow exported data to depend on private declarations, and the
statement stage requires proof obligations to be separate `:= sorry`
declarations.  They are construction laws, not competing mathematical owners.
-/

@[expose] public section

open CategoryTheory LinearMap LocalizedModule IsLocalizedModule

universe u v w

noncomputable section

section LocalizationMap

variable {R : Type u} [CommSemiring R]

local notation "Away" => LocalizedModule.Away

/-- Legacy source-facing name for the canonical equivalence obtained by
localizing an `R`-linear equivalence away from `a`. -/
noncomputable abbrev awayLocalizeLinearEquiv
    {M : Type v} {N : Type w} [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N]
    (a : R) (e : M ≃ₗ[R] N) :
    Away a M ≃ₗ[R] Away a N :=
  LocalizedModule.Away.mapEquiv a e

#check @LocalizedModule.Away.map
#check @LocalizedModule.Away.mapEquiv
#print axioms LocalizedModule.Away.mapEquiv
#print axioms awayLocalizeLinearEquiv

end LocalizationMap

section

variable {R : Type u} [CommRing R]
variable {n : ℕ}

local notation "Away" => LocalizedModule.Away

#check @iteratedLocalizedModuleMkLinearMap

#check @awayEqLinearEquiv

#print axioms iteratedLocalizedModuleMkLinearMap
#print axioms awayEqLinearEquiv

namespace AwayModuleGlueing

variable {f : Fin n → R} 

/-! The chapter datum keeps its source-facing `LinearEquiv.trans` cocycle and
the finite `Fin n` presentation.  The following view exposes the same
concrete local pieces and overlap maps through the generalized ReasLib owner;
the cocycle conversion is proposition-valued because the two presentations
normalize triple products differently. -/

/-! The finite chapter presentation also needs a morphism layer for the
formal-glueing category in Chapter 15.  Its record fields preserve the source
constructor and reduction behavior; `toGluingHom` exposes the same maps and
overlap squares through the generalized ReasLib owner. -/

namespace Hom

variable {f : Fin n → R} 

end Hom

#check @LocalizedModule.Away.Gluing.Hom

end AwayModuleGlueing

end
