/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.CategoryTheory.MonoidalCategory.TensorPower
public import ReasLib.CategoryTheory.InverseSystem.Sequential
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import ReasLib.Algebra.Category.ModuleCat.Topology.Limit
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections.Extension
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Spec
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.OpenComplement
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.CohomologicalDimension
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Mathlib.RingTheory.PowerSeries.Ideal
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian

/-!
# A punctured spectrum for formal sections

Let `k` be a field and set `A = k[x, y][[s, t]]/(xs - yt)`. This file sets up the
formal-sections example on the complement of `V(x, y, s, t)` in `Spec A`, with
ideal of definition `I = (s, t)` for the completion.

On `D(x)` and `D(y)` the local fractions are `t / x` and `s / y`, respectively.
The equation `xs = yt` identifies these fractions on their overlap. The union
`D(x) ∪ D(y)` contains the vanishing locus of `I` on the punctured spectrum.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry
open SheafOfModules.RingedSite.IdealSheaf

noncomputable section

universe u

namespace FormalSectionsSharpness

/-- The coefficient ring `k[x, y]` in the formal-sections example. -/
abbrev CoefficientRing (k : Type u) [CommRing k] := MvPolynomial (Fin 2) k

/-- The ambient ring `k[x, y][[s, t]]`, represented by multivariable power series. -/
abbrev AmbientRing (k : Type u) [CommRing k] := MvPowerSeries (Fin 2) (CoefficientRing k)

/-- The coefficient variable `x` in `k[x, y]`, embedded into the power-series ring. -/
abbrev x₀ (k : Type u) [CommRing k] : AmbientRing k :=
  MvPowerSeries.C (MvPolynomial.X (0 : Fin 2))

/-- The coefficient variable `y` in `k[x, y]`, embedded into the power-series ring. -/
abbrev y₀ (k : Type u) [CommRing k] : AmbientRing k :=
  MvPowerSeries.C (MvPolynomial.X (1 : Fin 2))

/-- The formal power-series variable `s`. -/
abbrev s₀ (k : Type u) [CommRing k] : AmbientRing k := MvPowerSeries.X (0 : Fin 2)

/-- The formal power-series variable `t`. -/
abbrev t₀ (k : Type u) [CommRing k] : AmbientRing k := MvPowerSeries.X (1 : Fin 2)

/-- The relation `xs - yt` defining the quotient ring. -/
abbrev relation (k : Type u) [CommRing k] : AmbientRing k := x₀ k * s₀ k - y₀ k * t₀ k

/-- The quotient ring `A = k[x, y][[s, t]]/(xs - yt)`. -/
abbrev Ring (k : Type u) [CommRing k] : Type u :=
  AmbientRing k ⧸ Ideal.span ({relation k} : Set (AmbientRing k))

/-- The image of `x` in `A`. -/
abbrev x (k : Type u) [CommRing k] : Ring k := Ideal.Quotient.mk _ (x₀ k)

/-- The image of `y` in `A`. -/
abbrev y (k : Type u) [CommRing k] : Ring k := Ideal.Quotient.mk _ (y₀ k)

/-- The image of `s` in `A`. -/
abbrev s (k : Type u) [CommRing k] : Ring k := Ideal.Quotient.mk _ (s₀ k)

/-- The image of `t` in `A`. -/
abbrev t (k : Type u) [CommRing k] : Ring k := Ideal.Quotient.mk _ (t₀ k)

/-- The ideal `I = (s, t)` in `A`. -/
abbrev idealI (k : Type u) [CommRing k] : Ideal (Ring k) := Ideal.span ({s k, t k} : Set (Ring k))

/-- The ideal `𝔞 = (x, y, s, t)` in `A`. -/
abbrev deletedIdeal (k : Type u) [CommRing k] : Ideal (Ring k) :=
  Ideal.span ({x k, y k, s k, t k} : Set (Ring k))

/-- The inclusion `(s, t) ⊆ (x, y, s, t)`. -/
theorem idealI_le_deletedIdeal (k : Type u) [CommRing k] : idealI k ≤ deletedIdeal k := by
  apply Ideal.span_mono
  intro a ha
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
  rcases ha with rfl | rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- The punctured affine spectrum `X = Spec(A) - V(𝔞)`. -/
noncomputable def puncturedOpen (k : Type u) [Field k] :
    (Spec (CommRingCat.of (Ring k))).Opens :=
  (Scheme.idealSheafDataOfIdealOnSpec (deletedIdeal k)).openComplement

/-- The punctured-open construction is the complement of the deleted ideal. -/
theorem puncturedOpen_def (k : Type u) [Field k] :
    puncturedOpen k = (Scheme.idealSheafDataOfIdealOnSpec (deletedIdeal k)).openComplement := rfl

/-- The ideal sheaf `I 𝒪_X` on the punctured spectrum. -/
noncomputable abbrev idealSheaf (k : Type u) [Field k] :
    (puncturedOpen k).toScheme.IdealSheafData :=
  (Scheme.idealSheafDataOfIdealOnSpec (idealI k)).comap (puncturedOpen k).ι

/-- The structure sheaf of the punctured spectrum as a module over itself. -/
noncomputable abbrev structureModule (k : Type u) [Field k] :
    (puncturedOpen k).toScheme.Modules := SheafOfModules.unit (puncturedOpen k).toScheme.ringCatSheaf

/-- The restriction to `V` of an element of `A`, viewed as a regular function on `X`. -/
noncomputable def elementOnNeighborhood (k : Type u) [Field k] (V : (puncturedOpen k).toScheme.Opens)
    (a : Ring k) : Γ((puncturedOpen k).toScheme, V) :=
  (puncturedOpen k).toScheme.presheaf.map V.leTop.op
    (Scheme.Hom.globalSectionsMap (puncturedOpen k).ι a)

/-- Restriction to a neighborhood is the structure-sheaf restriction of the corresponding global function. -/
theorem elementOnNeighborhood_def (k : Type u) [Field k]
    (V : (puncturedOpen k).toScheme.Opens) (a : Ring k) :
    elementOnNeighborhood k V a =
      (puncturedOpen k).toScheme.presheaf.map V.leTop.op
        (Scheme.Hom.globalSectionsMap (puncturedOpen k).ι a) := rfl

-- Local declaration justification (metaprogramming implementation): Lean's module system
-- must expose the private cover body to the public neighborhood and gluing constructions.
set_option backward.privateInPublic true in
/-- The two principal opens on which the rational section has its displayed formulas. -/
private def fractionCover (k : Type u) [Field k] : Bool → (puncturedOpen k).toScheme.Opens
  | true => (puncturedOpen k).toScheme.basicOpen
      (Scheme.Hom.globalSectionsMap (puncturedOpen k).ι (x k))
  | false => (puncturedOpen k).toScheme.basicOpen
      (Scheme.Hom.globalSectionsMap (puncturedOpen k).ι (y k))

-- Local declaration justification (metaprogramming implementation): Lean's exposed public
-- neighborhood needs access to the private principal-open cover.
set_option backward.privateInPublic true in
/-- The neighborhood where `t / x = s / y` is regular. -/
noncomputable def rationalSectionNeighborhood (k : Type u) [Field k] :
    (puncturedOpen k).toScheme.Opens := ⨆ i, fractionCover k i

-- Local declaration justification (metaprogramming implementation): Lean's module system
-- must expose the private fraction family to the public gluing construction.
set_option backward.privateInPublic true in
/-- The local section given by `t / x` on `D(x)` and `s / y` on `D(y)`. -/
private noncomputable def fractionLocalSection (k : Type u) [Field k] :
    ∀ i, Γ((structureModule k), fractionCover k i)
  | true => elementOnNeighborhood k (fractionCover k true) (t k) *
      Ring.inverse (elementOnNeighborhood k (fractionCover k true) (x k))
  | false => elementOnNeighborhood k (fractionCover k false) (s k) *
      Ring.inverse (elementOnNeighborhood k (fractionCover k false) (y k))

-- Local declaration justification (metaprogramming implementation): Lean's module system
-- must expose the private overlap law to the public gluing construction.

-- Local declaration justification (metaprogramming implementation): Lean's exposed public
-- gluing needs access to the private cover, local fractions, and overlap law.

/-- The neighborhood contains the support of `I 𝒪_X`. -/
theorem rationalSectionNeighborhood_containsIdealSupport (k : Type u) [Field k] :
    ((idealSheaf k).support : Set (puncturedOpen k)) ⊆ rationalSectionNeighborhood k := by
  intro p hp
  simp only [rationalSectionNeighborhood, fractionCover]
  change p ∈ (⨆ i : Bool, match i with
    | true => (puncturedOpen k).toScheme.basicOpen
        ((Scheme.Hom.globalSectionsMap (puncturedOpen k).ι) (x k))
    | false => (puncturedOpen k).toScheme.basicOpen
        ((Scheme.Hom.globalSectionsMap (puncturedOpen k).ι) (y k)))
  rw [TopologicalSpace.Opens.mem_iSup]
  simp only [Bool.exists_bool]
  have hbasic (z : Ring k) :
      p ∈ (puncturedOpen k).toScheme.basicOpen
          ((Scheme.Hom.globalSectionsMap (puncturedOpen k).ι) z) ↔
        (puncturedOpen k).ι p ∈
          (Spec (CommRingCat.of (Ring k))).basicOpen
            ((Scheme.ΓSpecIso (CommRingCat.of (Ring k))).inv z) := by
    have hopen := Scheme.Hom.preimage_basicOpen_top (puncturedOpen k).ι
      ((Scheme.ΓSpecIso (CommRingCat.of (Ring k))).inv z)
    change p ∈ (puncturedOpen k).toScheme.basicOpen
      (((Scheme.ΓSpecIso (CommRingCat.of (Ring k))).inv ≫
        Scheme.Hom.appTop (puncturedOpen k).ι).hom z) ↔ _
    exact Iff.of_eq (congrArg (fun V => p ∈ V) hopen.symm)
  have hsupport : ∀ z ∈ idealI k, z ∈ ((puncturedOpen k).ι p).asIdeal := by
    change ((p : (puncturedOpen k).toScheme) ∈
      ((Scheme.idealSheafDataOfIdealOnSpec (idealI k)).comap
        (puncturedOpen k).ι).support) at hp
    rw [Scheme.IdealSheafData.support_comap] at hp
    change (puncturedOpen k).ι (p : (puncturedOpen k).toScheme) ∈
      (Scheme.idealSheafDataOfIdealOnSpec (idealI k)).support at hp
    change (puncturedOpen k).ι (p : (puncturedOpen k).toScheme) ∈
      (Scheme.IdealSheafData.ofIdealTop
        ((idealI k).comap (CommRingCat.Hom.hom
          (Scheme.ΓSpecIso (CommRingCat.of (Ring k))).hom))).support at hp
    have hp0 := (Scheme.IdealSheafData.mem_support_iff.mp hp)
      ⟨⊤, isAffineOpen_top _⟩
    simp only [Scheme.IdealSheafData.ofIdealTop_ideal] at hp0
    rw [AlgebraicGeometry.Spec_zeroLocus] at hp0
    change (show PrimeSpectrum (Ring k) from (puncturedOpen k).ι p) ∈
      PrimeSpectrum.zeroLocus _ at hp0
    rw [PrimeSpectrum.mem_zeroLocus] at hp0
    intro z hz
    apply hp0
    change (Scheme.ΓSpecIso (CommRingCat.of (Ring k))).inv z ∈
      Ideal.map
        (CommRingCat.Hom.hom ((Spec (CommRingCat.of (Ring k))).presheaf.map
          (homOfLE (show (⊤ : (Spec (CommRingCat.of (Ring k))).Opens) ≤ ⊤ by rfl)).op))
        (Ideal.comap (CommRingCat.Hom.hom
          (Scheme.ΓSpecIso (CommRingCat.of (Ring k))).hom) (idealI k))
    exact Ideal.mem_map_of_mem
      (CommRingCat.Hom.hom ((Spec (CommRingCat.of (Ring k))).presheaf.map
        (homOfLE (show (⊤ : (Spec (CommRingCat.of (Ring k))).Opens) ≤ ⊤ by rfl)).op))
      (I := Ideal.comap (CommRingCat.Hom.hom
        (Scheme.ΓSpecIso (CommRingCat.of (Ring k))).hom) (idealI k))
      (x := (Scheme.ΓSpecIso (CommRingCat.of (Ring k))).inv z)
      (Ideal.mem_comap.mpr (by simpa using hz))
  by_contra h
  push Not at h
  have hxnot : (show PrimeSpectrum (Ring k) from (puncturedOpen k).ι p) ∉
      PrimeSpectrum.basicOpen (x k) := by
    intro hx
    apply h.2
    apply (hbasic (x k)).mpr
    rw [AlgebraicGeometry.basicOpen_eq_of_affine]
    exact hx
  have hynot : (show PrimeSpectrum (Ring k) from (puncturedOpen k).ι p) ∉
      PrimeSpectrum.basicOpen (y k) := by
    intro hy
    apply h.1
    apply (hbasic (y k)).mpr
    rw [AlgebraicGeometry.basicOpen_eq_of_affine]
    exact hy
  have hxmem : x k ∈ ((puncturedOpen k).ι p).asIdeal :=
    not_not.mp ((not_congr (PrimeSpectrum.mem_basicOpen (x k) _)).mp hxnot)
  have hymem : y k ∈ ((puncturedOpen k).ι p).asIdeal :=
    not_not.mp ((not_congr (PrimeSpectrum.mem_basicOpen (y k) _)).mp hynot)
  have hsmem := hsupport (s k) (by exact Ideal.subset_span (by simp [idealI]))
  have htmem := hsupport (t k) (by exact Ideal.subset_span (by simp [idealI]))
  have hdelIdeal : deletedIdeal k ≤ ((puncturedOpen k).ι p).asIdeal := by
    apply (Ideal.span_le).2
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact hxmem
    · exact hymem
    · exact hsmem
    · exact htmem
  have hdel : (puncturedOpen k).ι p ∈
      (Scheme.idealSheafDataOfIdealOnSpec (deletedIdeal k)).support := by
    let hdData := Scheme.IdealSheafData.ofIdealTop
      ((deletedIdeal k).comap (CommRingCat.Hom.hom
        (Scheme.ΓSpecIso (CommRingCat.of (Ring k))).hom))
    change (puncturedOpen k).ι (p : (puncturedOpen k).toScheme) ∈ (hdData.support : Set _)
    rw [Scheme.IdealSheafData.coe_support_ofIdealTop]
    rw [AlgebraicGeometry.Spec_zeroLocus]
    change (show PrimeSpectrum (Ring k) from (puncturedOpen k).ι p) ∈
      PrimeSpectrum.zeroLocus _
    rw [PrimeSpectrum.mem_zeroLocus]
    intro z hz
    apply hdelIdeal
    simpa using hz
  exact p.2 hdel

-- Local declaration justification (metaprogramming implementation): Lean's module system
-- must expose the private covering law to the public quotient-stage construction.
set_option backward.privateInPublic true in
/-- The neighborhood and the complement of the ideal support cover `X`. -/
private theorem rationalSectionNeighborhood_cover (k : Type u) [Field k] :
    rationalSectionNeighborhood k ⊔ (idealSheaf k).openComplement = ⊤ := by
  apply top_unique
  intro p _
  by_cases hp : p ∈ (idealSheaf k).support
  · exact Or.inl (rationalSectionNeighborhood_containsIdealSupport k hp)
  · exact Or.inr hp

-- Local declaration justification (metaprogramming implementation): Lean's module system
-- must expose the private vanishing law to the public quotient-stage construction.

-- Local declaration justification (metaprogramming implementation): Lean's exposed public
-- stage construction needs access to the private covering and vanishing laws.

-- Local declaration justification (metaprogramming implementation): Lean's module system
-- must expose the private compatibility law to the public inverse-limit construction.

-- Local declaration justification (metaprogramming implementation): Lean's exposed public
-- limit construction needs access to the private stage-compatibility law.

end FormalSectionsSharpness
