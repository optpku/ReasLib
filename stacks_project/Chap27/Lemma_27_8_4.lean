/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.BasicOpen
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated.Exact
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

variable {A M N P : Type u} [CommRing A]
variable [AddCommGroup M] [Module A M]
variable [AddCommGroup N] [Module A N]
variable [AddCommGroup P] [Module A P]
variable (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜]
variable (ℳ : ℤ → Submodule ℤ M) (ℵ : ℤ → Submodule ℤ N)
variable (calP : ℤ → Submodule ℤ P)
variable [DirectSum.Decomposition ℳ] [DirectSum.Decomposition ℵ]
variable [DirectSum.Decomposition calP]
variable [SetLike.GradedSMul 𝒜 ℳ] [SetLike.GradedSMul 𝒜 ℵ]
variable [SetLike.GradedSMul 𝒜 calP]

/- Lemma 27.8.4: the sheaf associated to a graded module on `Proj 𝒜` is the sheaf of locally
representable degree-zero homogeneous fractions. -/

section LocalDescriptions

variable {d e : ℕ} (f : 𝒜 d) (hd : 0 < d) (g : 𝒜 e) (he : 0 < e)

/- On a positive-degree standard open, functions are the degree-zero homogeneous localization
of the graded ring. -/
#check
  (AlgebraicGeometry.Proj.basicOpenIsoAway 𝒜 (f : A) f.2 hd :
    CommRingCat.of (HomogeneousLocalization.Away 𝒜 (f : A)) ≅
      Γ(Proj 𝒜, Proj.basicOpen 𝒜 (f : A)))

/- The canonical comparison on a positive-degree standard open is a linear map from degree-zero
homogeneous fractions to associated-sheaf sections. -/

/- On a positive-degree standard open, associated-sheaf sections are identified by the
canonical fraction-to-section map. -/

variable (hgf : Proj.basicOpen 𝒜 (g : A) ≤ Proj.basicOpen 𝒜 (f : A))

/- Restriction of functions along `D₊(g) ≤ D₊(f)` is the canonical map of degree-zero
homogeneous localizations. -/

/- The standard-open affine-chart identifications intertwine sheaf restriction with the
canonical map of degree-zero homogeneous localizations. -/

/- The canonical map from degree zero to global functions is compatible with every positive
standard-open chart. -/
#check
  (AlgebraicGeometry.Proj.awayι_toSpecZero 𝒜 (f : A) f.2 hd :
    AlgebraicGeometry.Proj.awayι 𝒜 (f : A) f.2 hd ≫
        AlgebraicGeometry.Proj.toSpecZero 𝒜 =
      AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom
          (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers (f : A)))))

/- The restriction map on associated-module fractions is the canonical linear comparison of
the two degree-zero homogeneous localizations. -/

/- Restriction of associated-sheaf sections agrees with the canonical localized-module map in
the same direction. -/

/- The degree-zero map to global sections restricts on each positive-degree standard open to
the fraction with denominator one. -/

end LocalDescriptions

section StalksAndGlobalSections

variable (x : Proj 𝒜)

/- The structure-sheaf stalk at a projective point is the degree-zero homogeneous localization
at its corresponding homogeneous prime. -/
#check
  (AlgebraicGeometry.Proj.stalkIso 𝒜 x :
    (Proj 𝒜).presheaf.stalk x ≅
      CommRingCat.of
        (HomogeneousLocalization.AtPrime 𝒜 x.asHomogeneousIdeal.toIdeal))

/- The associated-sheaf stalk has a canonical linear map to the degree-zero homogeneous
localization at the corresponding projective point. -/

/- The canonical map from the associated-sheaf stalk to the degree-zero module localization at
the corresponding homogeneous prime is bijective. -/

/- The canonical ring map from degree zero to global functions is induced by
`Proj.toSpecZero`. -/
#check
  (AlgebraicGeometry.Proj.AssociatedModule.degreeZeroRingHom 𝒜 :
    𝒜 0 →+* (Proj 𝒜).presheaf.obj (op ⊤))

/- The canonical module map from degree zero to global associated-sheaf sections is linear over
the canonical degree-zero ring map. -/

/- On every stalk, the degree-zero global-section map is the fraction with denominator one. -/

end StalksAndGlobalSections

section Functoriality

variable (φ φ' : M →ₗ[A] N) (ψ : N →ₗ[A] P) (Q : Submonoid A)
variable (hφ : ∀ i : ℤ, Set.MapsTo φ (ℳ i) (ℵ i))
variable (hφ' : ∀ i : ℤ, Set.MapsTo φ' (ℳ i) (ℵ i))
variable (hψ : ∀ i : ℤ, Set.MapsTo ψ (ℵ i) (calP i))

/- A degree-preserving linear map induces a linear map on every degree-zero homogeneous
localization. -/

/- A degree-preserving linear map induces a canonical morphism of associated sheaves. -/

/- Associated-sheaf maps preserve identities. -/

/- Associated-sheaf maps preserve composition. -/

/- Associated-sheaf maps preserve zero morphisms. -/

/- Associated-sheaf maps preserve addition. -/

/- Standard-open fraction-to-section maps are natural in degree-preserving maps. -/

/- The stalk identifications are natural in degree-preserving maps. -/

/- The degree-zero maps to global sections are natural in degree-preserving maps. -/

variable (hExact : Function.Exact φ ψ)

/- An exact pair of degree-preserving maps determines its short complex of associated
sheaves. -/

/- Exact pairs of degree-preserving maps induce exact short complexes of associated sheaves. -/

end Functoriality

end AlgebraicGeometry
