/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections.Length
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.AffineAlgebraization
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent
public import Mathlib.Algebra.Regular.Defs
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import ReasLib.Topology.Sheaves.Abelian.Over
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Euler characteristics of coherent triples

Let `A` be a Noetherian local ring and `f` an element of its maximal ideal.
The input consists of a coherent module on the punctured spectrum of `A`,
a coherent module on `Spec (A ⧸ (f))`, and an isomorphism comparing them
on the punctured hypersurface. Multiplication by `f` is assumed to be
injective on sections of the first module.

`IsEulerValue` realizes an integer as the section-length defect of a
comparison map on the hypersurface. The map comes from a coherent
extension to `Spec A` on which multiplication by `f` is also injective,
and it must agree with the given isomorphism over the punctured locus.
`eulerCharacteristic` chooses a represented integer if one exists and
returns zero otherwise.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.CoherentTriple

/-- An integer is an Euler value when it is the section-length defect of a coherent
extension whose multiplication by the defining element is injective and whose closed-fiber
map is compatible with the canonical pullback–restriction isomorphism. -/
def IsEulerValue (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (f : A) (hf_mem : f ∈ IsLocalRing.maximalIdeal A) :
    let S := AffineAlgebraizationSetup.ofIdeals (Ideal.span {f})
      (IsLocalRing.maximalIdeal A)
      ((Ideal.span_singleton_le_iff_mem (IsLocalRing.maximalIdeal A)).mpr hf_mem)
    let U₀ := S.y ⁻¹ᵁ S.U
    ∀ (F : S.U.toScheme.Modules) (F₀ : S.Y.Modules) [F.IsCoherent] [F₀.IsCoherent],
      (∀ V : S.U.toScheme.Opens, Function.Injective
        (F.smul (S.U.toScheme.presheaf.map V.leTop.op (S.U.ι.appTop
          ((Scheme.ΓSpecIso (CommRingCat.of A)).inv f)))).asHom.hom) →
      (α : (pullback (S.y ∣_ S.U)).obj F ≅ F₀.restrict U₀.ι) →
      ℤ → Prop := by
  let S := AffineAlgebraizationSetup.ofIdeals (Ideal.span {f})
    (IsLocalRing.maximalIdeal A)
    ((Ideal.span_singleton_le_iff_mem (IsLocalRing.maximalIdeal A)).mpr hf_mem)
  let U₀ := S.y ⁻¹ᵁ S.U
  exact fun F F₀ _ _ hF α z =>
    ∃ F' : S.X.Modules, F'.IsCoherent ∧
      (∀ V : S.X.Opens, Function.Injective
        (F'.smul (S.X.presheaf.map V.leTop.op
          ((Scheme.ΓSpecIso (CommRingCat.of A)).inv f))).asHom.hom) ∧
      ∃ (α' : F'.restrict S.U.ι ≅ F) (β : (pullback S.y).obj F' ⟶ F₀),
        (pullback (S.y ∣_ S.U)).map α'.hom ≫ α.hom =
            (pullbackRestrictIso S.y S.U F').hom ≫
              (restrictFunctor U₀.ι).map β ∧
          z = sectionLengthDefect S.y β

/-- The intrinsic Euler characteristic is the chosen integer represented by an admissible
comparison, with value zero only when no such integer is represented. -/
noncomputable def eulerCharacteristic (A : Type u) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (f : A) (hf_mem : f ∈ IsLocalRing.maximalIdeal A) :
    let S := AffineAlgebraizationSetup.ofIdeals (Ideal.span {f})
      (IsLocalRing.maximalIdeal A)
      ((Ideal.span_singleton_le_iff_mem (IsLocalRing.maximalIdeal A)).mpr hf_mem)
    let U₀ := S.y ⁻¹ᵁ S.U
    ∀ (F : S.U.toScheme.Modules) (F₀ : S.Y.Modules) [F.IsCoherent] [F₀.IsCoherent],
      (hF : ∀ V : S.U.toScheme.Opens, Function.Injective
        (F.smul (S.U.toScheme.presheaf.map V.leTop.op (S.U.ι.appTop
          ((Scheme.ΓSpecIso (CommRingCat.of A)).inv f)))).asHom.hom) →
      (α : (pullback (S.y ∣_ S.U)).obj F ≅ F₀.restrict U₀.ι) → ℤ :=
  fun F F₀ _ _ hF α => by
    classical
    exact if h : ∃ z, IsEulerValue A f hf_mem F F₀ hF α z then Classical.choose h else 0

end AlgebraicGeometry.Scheme.Modules.CoherentTriple
