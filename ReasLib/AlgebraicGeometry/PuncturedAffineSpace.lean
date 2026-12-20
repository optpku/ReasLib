/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import ReasLib.AlgebraicGeometry.PrimeSpectrum.Notation
import Mathlib.Tactic.CrossRefAttribute

/-!
# Punctured affine spaces

This file relates mathlib's relative affine-space model to the polynomial
prime-spectrum model, and owns the zero section and its open complement.
-/

@[expose] public section

open PrimeSpectrum CategoryTheory Opposite
open scoped AlgebraicGeometry PrimeSpectrum

noncomputable section

universe u v

namespace AlgebraicGeometry.PuncturedAffineSpace

section CoordinateModel

variable (ι : Type v) (k : Type u) [CommRing k]

/-- The polynomial coordinate ring of affine space with coordinate type `ι`. -/
@[stacks 01IL "polynomial coordinate ring", stacks 01JD "affine-space coordinate ring",
  stacks 01K8 "infinite affine-space coordinate ring", stacks 01KL "doubled-affine coordinate ring",
  stacks 01KX "punctured-projective coordinate ring"]
abbrev coordinateRing : Type (max u v) := MvPolynomial ι k

/-- The prime-spectrum coordinate model of affine space. -/
@[stacks 01IL "polynomial spectrum model", stacks 01JD "polynomial affine-space model",
  stacks 01K8 "infinite polynomial spectrum", stacks 01KL "doubled-affine underlying model",
  stacks 01KX "punctured projective-space source model"]
abbrev coordinateSpectrum : Scheme.{max u v} :=
  Spec (CommRingCat.of (coordinateRing ι k))

/-- The coordinate function indexed by `i`. -/
@[stacks 01IL "affine coordinate function", stacks 01JD "affine-space coordinate",
  stacks 01K8 "infinite affine-space coordinate", stacks 01KL "doubled-affine coordinate",
  stacks 01KX "punctured-projective coordinate"]
abbrev coordinate (i : ι) : coordinateRing ι k := MvPolynomial.X i

/-- Evaluation at the origin as a `k`-algebra homomorphism, sending every coordinate to zero. -/
@[stacks 01IL "affine-origin algebra map", stacks 01JD "zero-section evaluation algebra map",
  stacks 01K8 "origin evaluation algebra map", stacks 01KL "doubled-affine origin evaluation",
  stacks 01KX "punctured-origin evaluation"]
abbrev evalAtOriginAlgHom : coordinateRing ι k →ₐ[k] k :=
  MvPolynomial.aeval (fun _ ↦ 0)

/-- The ring-hom view of evaluation at the origin. -/
@[stacks 01IL "affine-origin ring map", stacks 01JD "zero-section evaluation",
  stacks 01K8 "origin evaluation", stacks 01KL "doubled-affine origin evaluation",
  stacks 01KX "punctured-origin evaluation"]
abbrev evalAtOrigin : coordinateRing ι k →+* k :=
  (evalAtOriginAlgHom ι k).toRingHom

/-- The ideal of polynomial functions vanishing at the origin. -/
@[stacks 01JD "zero-section ideal", stacks 01K8 "origin ideal", stacks 01KX "punctured origin ideal"]
def originIdeal : Ideal (coordinateRing ι k) :=
  RingHom.ker (evalAtOrigin ι k)

/-- The punctured open in the coordinate model, as the union of all coordinate basic opens. -/
@[stacks 01IL "coordinate punctured affine space", stacks 01JD "punctured affine-space overlap",
  stacks 01K8 "punctured infinite spectrum", stacks 01KL "punctured doubled-affine overlap",
  stacks 01KX "punctured projective-space source"]
def coordinatePuncturedOpen : (coordinateSpectrum ι k).Opens :=
  ⨆ i : ι, D(coordinate ι k i)

end CoordinateModel

section CoordinateZeroSection

variable (ι : Type u) (k : Type u) [CommRing k]

/-- The structure morphism of the coordinate-spectrum model. -/
@[stacks 01IL "coordinate-spectrum structure morphism", stacks 01JD "affine-space structure morphism",
  stacks 01K8 "infinite affine-space structure morphism", stacks 01KL "doubled-affine structure morphism",
  stacks 01KX "punctured-projective structure morphism"]
noncomputable abbrev coordinateSpectrumToBase :
    coordinateSpectrum ι k ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.C : k →+* coordinateRing ι k))

/-- The zero section of the coordinate-spectrum model. -/
@[stacks 01JD "coordinate zero section", stacks 01K8 "coordinate origin section",
  stacks 01KL "doubled-affine zero section", stacks 01KX "punctured-origin section"]
noncomputable abbrev coordinateZeroSection :
    Spec (CommRingCat.of k) ⟶ coordinateSpectrum ι k :=
  Spec.map (CommRingCat.ofHom (evalAtOrigin ι k))

end CoordinateZeroSection

section CoordinateOrigin

variable (ι : Type v) (k : Type u) [CommRing k] [IsDomain k]

/-- The origin point in the coordinate model, represented by the prime kernel of evaluation. -/
@[stacks 01IL "coordinate origin", stacks 01JD "coordinate affine-space origin",
  stacks 01K8 "coordinate infinite origin", stacks 01KL "coordinate doubled-affine origin"]
def coordinateOrigin : PrimeSpectrum (coordinateRing ι k) :=
  ⟨originIdeal ι k, RingHom.ker_isPrime (evalAtOrigin ι k)⟩

end CoordinateOrigin

section CoordinateField

variable (ι : Type v) (k : Type u) [Field k]

end CoordinateField

section CanonicalModel

variable (ι : Type u) (k : Type u) [CommRing k]

/-- Affine space over `Spec(k)` in mathlib's canonical relative `AffineSpace` model. -/
@[stacks 01IL "relative affine-plane model", stacks 01JD "relative affine-space model",
  stacks 01K8 "relative infinite affine space", stacks 01KL "relative doubled-affine model",
  stacks 01KX "relative punctured-projective source"]
abbrev affineSpace : Scheme.{u} :=
  𝔸(ULift.{u} ι; Spec (CommRingCat.of k))

/-- The canonical structure morphism `𝔸^ι_k ⟶ Spec(k)`. -/
@[stacks 01IL "relative affine-space structure morphism", stacks 01JD "affine-space structure morphism",
  stacks 01K8 "infinite affine-space structure morphism", stacks 01KL "doubled-affine structure morphism",
  stacks 01KX "punctured-projective structure morphism"]
abbrev toBase : affineSpace ι k ⟶ Spec (CommRingCat.of k) :=
  affineSpace ι k ↘ Spec (CommRingCat.of k)

/-- The canonical comparison from relative affine space to its polynomial coordinate spectrum. -/
@[stacks 01IL "affine-space/polynomial-spectrum comparison", stacks 01JD "affine-space comparison",
  stacks 01K8 "infinite affine-space comparison", stacks 01KL "doubled-affine comparison",
  stacks 01KX "punctured-projective affine-space comparison"]
noncomputable def coordinateModelIso :
    affineSpace ι k ≅ coordinateSpectrum ι k :=
  AffineSpace.SpecIso (ULift.{u} ι) (CommRingCat.of k) ≪≫
    Scheme.Spec.mapIso
      (MvPolynomial.renameEquiv k
        (Equiv.ulift : ULift.{u} ι ≃ ι)).symm.toRingEquiv.toCommRingCatIso.op

namespace coordinateModelIso

end coordinateModelIso

/-- The polynomial coordinate ring is canonically isomorphic to global sections of relative
affine space. -/
@[stacks 01IL "affine-space global-sections model", stacks 01JD "affine-space global-sections model",
  stacks 01K8 "infinite affine-space global sections", stacks 01KL "doubled-affine global sections",
  stacks 01KX "punctured-projective global sections"]
noncomputable def coordinateRingGlobalSectionsIso :
    CommRingCat.of (coordinateRing ι k) ≅ Scheme.Γ.obj (op (affineSpace ι k)) :=
  (Scheme.ΓSpecIso (CommRingCat.of (coordinateRing ι k))).symm ≪≫
    Scheme.Γ.mapIso (coordinateModelIso ι k).op

/-- The forward map of `coordinateRingGlobalSectionsIso`. -/
@[stacks 01IL "coordinate-to-global-sections map", stacks 01JD "affine-space coordinate-to-sections map",
  stacks 01K8 "infinite coordinate-to-sections map", stacks 01KL "doubled-affine coordinate-to-sections map"]
noncomputable abbrev coordinateRingToGlobalSections :
    CommRingCat.of (coordinateRing ι k) ⟶ Scheme.Γ.obj (op (affineSpace ι k)) :=
  (coordinateRingGlobalSectionsIso ι k).hom

/-- The `i`-th global coordinate section on canonical affine space. -/
@[stacks 01IL "global affine coordinate section", stacks 01JD "global affine-space coordinate section",
  stacks 01K8 "global infinite coordinate section", stacks 01KL "global doubled-affine coordinate section"]
noncomputable abbrev coordinateSection (i : ι) : Γ(affineSpace ι k, ⊤) :=
  coordinateRingToGlobalSections ι k (coordinate ι k i)

/-- The zero section of canonical relative affine space. -/
@[stacks 01JD "zero section", stacks 01K8 "origin zero section", stacks 01KL "doubled-affine zero section"]
noncomputable def zeroSection : Spec (CommRingCat.of k) ⟶ affineSpace ι k :=
  AffineSpace.homOfVector (𝟙 _) (fun _ ↦ 0)

namespace coordinateModelIso

end coordinateModelIso

/-- Punctured affine space in the canonical relative `AffineSpace` model. -/
@[stacks 01IL "punctured affine space", stacks 01JD "punctured affine-space overlap",
  stacks 01K8 "punctured infinite affine space", stacks 01KL "punctured doubled-affine overlap",
  stacks 01KX "punctured projective-space source"]
def puncturedOpen : (affineSpace ι k).Opens :=
  ⨆ i : ι, (affineSpace ι k).basicOpen (coordinateSection ι k i)

namespace coordinateModelIso

end coordinateModelIso

/-- The canonical map from the polynomial coordinate ring to global sections of punctured
affine space. -/
@[stacks 01IL "punctured-affine global-sections comparison"]
noncomputable abbrev globalSectionsComparison :
    CommRingCat.of (coordinateRing ι k) ⟶
      Scheme.Γ.obj (Opposite.op (puncturedOpen ι k).toScheme) :=
  coordinateRingToGlobalSections ι k ≫
    Scheme.Γ.map (puncturedOpen ι k).ι.op

end CanonicalModel

section AtLeastTwoCoordinates

variable (ι : Type u) (k : Type u) [CommRing k]

namespace globalSectionsComparison

end globalSectionsComparison

end AtLeastTwoCoordinates

section CanonicalField

variable (ι : Type u) (k : Type u) [Field k]

/-- The origin point of canonical affine space over a field. -/
@[stacks 01IL "affine-plane origin", stacks 01JD "affine-space origin",
  stacks 01K8 "infinite affine-space origin", stacks 01KL "doubled-affine origin"]
noncomputable def origin : affineSpace ι k :=
  zeroSection ι k (IsLocalRing.closedPoint k)

namespace coordinateModelIso

end coordinateModelIso

end CanonicalField

end AlgebraicGeometry.PuncturedAffineSpace
