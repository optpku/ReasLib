/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Algebra/Module/LocalizedModule/Colimit.lean
-/

module

public import Mathlib.Algebra.Colimit.Module
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import ReasLib.Algebra.Module.DirectLimit.ScalarAction
public import ReasLib.Algebra.Module.LocalizedModule.Away.Colimit

/-! ## Localization of a module as a directed colimit of away-localizations

For a commutative ring `R`, a multiplicative subset `S ⊆ R` and an `R`-module `M`, the
localization `S⁻¹M` is the directed colimit of the away-localizations `M_f = M[1/f]` over
`f ∈ S`, where `S` carries the divisibility preorder (`f ≤ g` iff `f ∣ g` in `R`) and the
transition map `M_f → M_g` for `f ∣ g` is the one induced by the universal property of
`M_f`.

This is Stacks 00CR.  Following the hint there, the colimit is identified with `S⁻¹M` by
showing that the canonical map `M → colim_{f ∈ S} M_f` satisfies the universal property of
the localization (`IsLocalizedModule`), so that `IsLocalizedModule.iso` produces the
equivalence.
-/

@[expose] public section

noncomputable section

open scoped Classical

universe u v

/-! ### The Stacks 00CR diagram -/

variable {R : Type u} [CommRing R] {S : Submonoid R}
variable {M : Type v} [AddCommGroup M] [Module R M]

open Submonoid (powers mem_powers)

instance Submonoid.Divisibility.isDirectedOrder {A : Type*} [CommMonoid A]
    {T : Submonoid A} : IsDirectedOrder T.Divisibility where
  directed a b :=
    ⟨.mk (a.val * b.val), dvd_mul_right (a.val : A) (b.val : A),
      dvd_mul_left (b.val : A) (a.val : A)⟩

namespace LocalizedModule

theorem isUnit_algebraMap_end_localizedModule_powers {a b : R} (h : a ∣ b)
    (x : powers a) :
    IsUnit (algebraMap R (Module.End R (LocalizedModule (powers b) M)) (x : R)) := by
  obtain ⟨n, hn⟩ := x.2
  have hb : IsUnit (algebraMap R (Module.End R (LocalizedModule (powers b) M)) a) :=
    Module.isUnit_algebraMap_end_of_dvd h
      (IsLocalizedModule.map_units (mkLinearMap (powers b) M) ⟨b, mem_powers b⟩)
  rw [← hn, map_pow]
  exact hb.pow n

/-- The existing restriction map of principal localizations preserves numerators. -/
theorem Away.divisibilityMap_comp_mkLinearMap {a b : S.Divisibility} (h : a ≤ b) :
    (Away.divisibilityMap S M h).hom ∘ₗ mkLinearMap (powers (a.val : R)) M =
      mkLinearMap (powers (b.val : R)) M := by
  ext m
  change Away.mapOfDvd (a.val : R) (b.val : R) h (mk m 1) = mk m 1
  simp [Away.mapOfDvd, Away.mapOfIsUnit, equivTensorProduct_apply_mk,
    equivTensorProduct_symm_apply_tmul_one, Localization.mk_one]

theorem Away.divisibilityMap_mkLinearMap {a b : S.Divisibility} (h : a ≤ b) (m : M) :
    (Away.divisibilityMap S M h).hom (mkLinearMap (powers (a.val : R)) M m) =
      mkLinearMap (powers (b.val : R)) M m :=
  LinearMap.congr_fun (Away.divisibilityMap_comp_mkLinearMap h) m

theorem Away.divisibilityMap_trans {a b c : S.Divisibility} (hab : a ≤ b) (hbc : b ≤ c) :
    (Away.divisibilityMap S M hbc).hom ∘ₗ (Away.divisibilityMap S M hab).hom =
      (Away.divisibilityMap S M (hab.trans hbc)).hom := by
  apply IsLocalizedModule.ext (powers (a.val : R)) (mkLinearMap (powers (a.val : R)) M)
    (isUnit_algebraMap_end_localizedModule_powers (dvd_trans hab hbc))
  rw [LinearMap.comp_assoc, Away.divisibilityMap_comp_mkLinearMap hab,
    Away.divisibilityMap_comp_mkLinearMap hbc, Away.divisibilityMap_comp_mkLinearMap]

instance : DirectedSystem
    (fun f : S.Divisibility => LocalizedModule (powers (f.val : R)) M)
    (fun _ _ h => (Away.divisibilityMap S M h).hom) where
  map_self a x := by
    have : (Away.divisibilityMap S M (le_refl a)).hom =
        LinearMap.id (M := LocalizedModule (powers (a.val : R)) M) := by
      apply IsLocalizedModule.linearMap_ext (powers (a.val : R))
        (mkLinearMap (powers (a.val : R)) M) (mkLinearMap (powers (a.val : R)) M)
      rw [Away.divisibilityMap_comp_mkLinearMap, LinearMap.id_comp]
    exact LinearMap.congr_fun this x
  map_map _ _ _ hij hjk x := LinearMap.congr_fun (Away.divisibilityMap_trans hij hjk) x

variable (S M) in
/-- The colimit `colim_{f ∈ S} M_f` of the Stacks 00CR diagram. -/
abbrev AwayColimit : Type (max u v) :=
  Module.DirectLimit (fun f : S.Divisibility => LocalizedModule (powers (f.val : R)) M)
    fun _ _ h => (Away.divisibilityMap S M h).hom

variable (S M) in
/-- The canonical map `M → colim_{f ∈ S} M_f`, embedding `M` at the index `1 ∈ S`. -/
noncomputable def awayColimitMk : M →ₗ[R] AwayColimit S M :=
  Module.DirectLimit.of R (S.Divisibility)
      (fun f : S.Divisibility => LocalizedModule (powers (f.val : R)) M)
      (fun _ _ h => (Away.divisibilityMap S M h).hom) (.mk 1) ∘ₗ
    mkLinearMap _ M

theorem awayColimitMk_apply (m : M) :
    awayColimitMk S M m = Module.DirectLimit.of R _ _ _ (Submonoid.Divisibility.mk (1 : S))
      (mkLinearMap (powers (((1 : S) : R))) M m) := rfl

@[simp]
theorem of_mk_one (i : S.Divisibility) (m : M) :
    Module.DirectLimit.of R _ _ _ i (mk m 1) = awayColimitMk S M m := by
  have h1i : Submonoid.Divisibility.mk (1 : S) ≤ i := one_dvd (i.val : R)
  rw [← mkLinearMap_apply, ← Away.divisibilityMap_mkLinearMap h1i m, Module.DirectLimit.of_f]
  rfl

theorem isUnit_algebraMap_end_of_stage_dvd {s : S} {g : S.Divisibility}
    (h : (s : R) ∣ (g.val : R)) :
    IsUnit (algebraMap R (Module.End R (LocalizedModule (powers (g.val : R)) M)) (s : R)) :=
  isUnit_algebraMap_end_localizedModule_powers h ⟨(s : R), mem_powers _⟩

/-- The canonical map `M → colim_{f ∈ S} M_f` exhibits the colimit as the localization of
`M` at `S`.  This is the universal-property formulation of Stacks 00CR. -/
instance : IsLocalizedModule S (awayColimitMk S M) where
  map_units s := Module.DirectLimit.isUnit_algebraMap_end fun i =>
    ⟨.mk (i.val * s), dvd_mul_right (i.val : R) (s : R),
      isUnit_algebraMap_end_of_stage_dvd (dvd_mul_left (s : R) (i.val : R))⟩
  surj z := by
    obtain ⟨i, x, rfl⟩ := Module.DirectLimit.exists_of z
    induction x using LocalizedModule.induction_on with
    | _ m t =>
      obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp t.2
      refine ⟨(m, i.val ^ n), ?_⟩
      rw [Submonoid.smul_def, ← map_smul, smul'_mk, SubmonoidClass.coe_pow, hn,
        ← Submonoid.smul_def, mk_cancel, of_mk_one]
  exists_of_eq {m m'} h := by
    obtain ⟨j, h1j, hj⟩ := Module.DirectLimit.exists_eq_of_of_eq h
    rw [Away.divisibilityMap_mkLinearMap, Away.divisibilityMap_mkLinearMap, mkLinearMap_apply,
      mkLinearMap_apply] at hj
    obtain ⟨u, hu⟩ := mk_eq.mp hj
    exact ⟨⟨(u : R), Submonoid.powers_le.mpr j.val.2 u.2⟩, by
      simpa [Submonoid.smul_def] using hu⟩

variable (S M) in
/-- **Stacks 00CR.** `S⁻¹M = colim_{f ∈ S} M_f`: the localization of `M` at `S` is the
directed colimit of the away-localizations `M_f` over `f ∈ S` with the divisibility
preorder, with transition maps `M_f → M_g` for `f ∣ g` induced by the universal
property. -/
@[stacks 00CR]
noncomputable def equivAwayColimit : LocalizedModule S M ≃ₗ[R] AwayColimit S M :=
  IsLocalizedModule.iso S (awayColimitMk S M)

@[simp]
theorem equivAwayColimit_mk_one (m : M) :
    equivAwayColimit S M (mk m 1) = awayColimitMk S M m :=
  IsLocalizedModule.iso_mk_one S _ m

/-- Each injection into the direct limit agrees with the canonical map to `S⁻¹M`. -/
@[simp]
theorem equivAwayColimit_symm_of (i : S.Divisibility) (x : LocalizedModule.Away (i.val : R) M) :
    (equivAwayColimit S M).symm (Module.DirectLimit.of R _ _ _ i x) =
      Away.toLocalizedModule S i.val x := by
  let stage := Module.DirectLimit.of R S.Divisibility
    (fun f : S.Divisibility => LocalizedModule (powers (f.val : R)) M)
    (fun _ _ h => (Away.divisibilityMap S M h).hom) i
  suffices (equivAwayColimit S M).symm.toLinearMap ∘ₗ stage =
      Away.toLocalizedModule S i.val from LinearMap.congr_fun this x
  apply IsLocalizedModule.ext (powers (i.val : R)) (mkLinearMap (powers (i.val : R)) M)
    (fun t => IsLocalizedModule.map_units (mkLinearMap S M)
      ⟨t.val, Submonoid.powers_le.mpr i.val.2 t.2⟩)
  rw [Away.toLocalizedModule, liftOfLE, IsLocalizedModule.liftOfLE_comp]
  ext m
  change (equivAwayColimit S M).symm (Module.DirectLimit.of R _ _ _ i (mk m 1)) = mk m 1
  rw [of_mk_one, ← equivAwayColimit_mk_one, LinearEquiv.symm_apply_apply]

end LocalizedModule
