/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.AffineOpen.NormCut
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Norm.Construction
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteLocallyFree.Operations

/-!
# Affine presentations of determinantal norm cuts

The saturation complement `W'` and finite prime avoidance give a principal orbit
neighbourhood `D(f) ≤ W'`. On the already affine `D(f)`, a local projective-section norm
or a supplied sheaf norm gives another principal open. Two native principal-open
affineness proofs give a Spec presentation independently of its norm-cut identification.
The finite locally free producer uses the descended local determinant norm, with no
supplied norm or section-algebra projectivity assumption.
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme.AffineOpenConstruction

variable {S : Scheme.{u}} (G : GroupoidScheme S) [IsFinite G.t.left]
  (N : Scheme.FiniteMorphismNorm G.s.left)

section ProjectiveSections

variable (W : G.U.left.affineOpens) (f : Γ(G.U.left, W))
  [Module.Finite (Γ(G.U.left, G.U.left.basicOpen f))
    (Γ(G.R.left, G.s.left ⁻¹ᵁ G.U.left.basicOpen f))]
  [Module.Projective (Γ(G.U.left, G.U.left.basicOpen f))
    (Γ(G.R.left, G.s.left ⁻¹ᵁ G.U.left.basicOpen f))]

/-- Compute the norm directly in the finite-projective section algebra over `D(f)`.
No global sheaf norm is an input to this local construction. -/
def projectiveNormSectionOnBasicOpen
    (hf : G.U.left.basicOpen f ≤ invariantInterior G W) :
    Γ(G.U.left, G.U.left.basicOpen f) :=
  Scheme.finiteProjectiveSectionNorm G.s.left (G.U.left.basicOpen f)
    (G.t.left.appLE W (G.s.left ⁻¹ᵁ G.U.left.basicOpen f)
      ((G.s.left.preimage_mono hf).trans (preimage_invariantInterior_le G W)) f)

/-- The determinantal basic open, constructed from the section algebra itself. -/
def projectiveAffineNormCut
    (hf : G.U.left.basicOpen f ≤ invariantInterior G W) : G.U.left.affineOpens :=
  ⟨G.U.left.basicOpen (projectiveNormSectionOnBasicOpen G W f hf),
    (W.2.basicOpen f).basicOpen _⟩

/-- The local determinantal basic open has a native Spec presentation. -/
def projectiveAffineNormCutPresentation
    (hf : G.U.left.basicOpen f ≤ invariantInterior G W) :
    Spec Γ(G.U.left, projectiveAffineNormCut G W f hf) ≅
      (projectiveAffineNormCut G W f hf : Scheme) :=
  (projectiveAffineNormCut G W f hf).2.isoSpec.symm

/-- The determinantal cut lies in the original principal open. -/
theorem projectiveAffineNormCut_le
    (hf : G.U.left.basicOpen f ≤ invariantInterior G W) :
    (projectiveAffineNormCut G W f hf : G.U.left.Opens) ≤ G.U.left.basicOpen f :=
  G.U.left.basicOpen_le _

end ProjectiveSections

/-- Restrict the norm of the target pullback to the already affine principal open `D(f)`. -/
def normSectionOnBasicOpen (W : G.U.left.affineOpens) (f : Γ(G.U.left, W))
    (hf : G.U.left.basicOpen f ≤ invariantInterior G W) :
    Γ(G.U.left, G.U.left.basicOpen f) :=
  G.U.left.presheaf.map (homOfLE hf).op (normSectionOfNorm G N W f)

/-- An actual affine open: the basic open of the restricted norm on the affine `D(f)`. -/
def affineNormCutOfSection (W : G.U.left.affineOpens) (f : Γ(G.U.left, W))
    (hf : G.U.left.basicOpen f ≤ invariantInterior G W) : G.U.left.affineOpens :=
  ⟨G.U.left.basicOpen (normSectionOnBasicOpen G N W f hf),
    (W.2.basicOpen f).basicOpen _⟩

/-- Without a condition on the supplied norm, this is exactly the intersection of `D(f)`
with its nonvanishing locus on `W'`. -/
theorem affineNormCutOfSection_eq_inf (W : G.U.left.affineOpens)
    (f : Γ(G.U.left, W)) (hf : G.U.left.basicOpen f ≤ invariantInterior G W) :
    (affineNormCutOfSection G N W f hf : G.U.left.Opens) =
      G.U.left.basicOpen f ⊓ normCutOfNorm G N W f :=
  G.U.left.basicOpen_res _ _

/-- The constructed affine cut is contained in `D(f)`. -/
theorem affineNormCutOfSection_le_basicOpen (W : G.U.left.affineOpens)
    (f : Γ(G.U.left, W)) (hf : G.U.left.basicOpen f ≤ invariantInterior G W) :
    (affineNormCutOfSection G N W f hf : G.U.left.Opens) ≤ G.U.left.basicOpen f :=
  G.U.left.basicOpen_le _

/-- The constructed affine cut lies in the invariant interior. -/
theorem affineNormCutOfSection_le_invariantInterior (W : G.U.left.affineOpens)
    (f : Γ(G.U.left, W)) (hf : G.U.left.basicOpen f ≤ invariantInterior G W) :
    (affineNormCutOfSection G N W f hf : G.U.left.Opens) ≤ invariantInterior G W :=
  (affineNormCutOfSection_le_basicOpen G N W f hf).trans hf

/-- The Spec presentation uses the proved affineness of two successive basic opens of `W`.
It does not use affineness or invertibility obtained from an admitted theorem. -/
def affineNormCutOfSectionPresentation (W : G.U.left.affineOpens)
    (f : Γ(G.U.left, W)) (hf : G.U.left.basicOpen f ≤ invariantInterior G W) :
    Spec Γ(G.U.left, affineNormCutOfSection G N W f hf) ≅
      (affineNormCutOfSection G N W f hf : Scheme) :=
  (affineNormCutOfSection G N W f hf).2.isoSpec.symm

/-- The actual affine chart morphism into the object scheme. -/
def affineNormCutOfSectionChart (W : G.U.left.affineOpens)
    (f : Γ(G.U.left, W)) (hf : G.U.left.basicOpen f ≤ invariantInterior G W) :
    Spec Γ(G.U.left, affineNormCutOfSection G N W f hf) ⟶ G.U.left :=
  (affineNormCutOfSection G N W f hf).2.fromSpec

/-- The chart is the presentation followed by the open-subscheme inclusion. -/
theorem affineNormCutOfSectionChart_eq (W : G.U.left.affineOpens)
    (f : Γ(G.U.left, W)) (hf : G.U.left.basicOpen f ≤ invariantInterior G W) :
    affineNormCutOfSectionChart G N W f hf =
      (affineNormCutOfSectionPresentation G N W f hf).hom ≫
        (affineNormCutOfSection G N W f hf : G.U.left.Opens).ι := rfl

/-- The range of the constructed chart is precisely the constructed affine open. -/
theorem range_affineNormCutOfSectionChart (W : G.U.left.affineOpens)
    (f : Γ(G.U.left, W)) (hf : G.U.left.basicOpen f ≤ invariantInterior G W) :
    Set.range (affineNormCutOfSectionChart G N W f hf) =
      (affineNormCutOfSection G N W f hf : Set G.U.left) :=
  (affineNormCutOfSection G N W f hf).2.range_fromSpec

/-- The source's norm cut, with the principal section chosen by proved finite prime avoidance. -/
def orbitAffineNormCut [IsFinite G.s.left] (u : G.U.left) (W : G.U.left.affineOpens)
    (hW : G.t.left '' (G.s.left ⁻¹' {u}) ⊆ W) : G.U.left.affineOpens :=
  affineNormCutOfSection G N W (orbitSection G u W hW) (orbitSection_spec G u W hW).2

/-- The actual Spec presentation of the orbit norm cut. -/
def orbitAffineNormCutPresentation [IsFinite G.s.left] (u : G.U.left)
    (W : G.U.left.affineOpens) (hW : G.t.left '' (G.s.left ⁻¹' {u}) ⊆ W) :
    Spec Γ(G.U.left, orbitAffineNormCut G N u W hW) ≅
      (orbitAffineNormCut G N u W hW : Scheme) :=
  affineNormCutOfSectionPresentation G N W (orbitSection G u W hW)
    (orbitSection_spec G u W hW).2

/-- The orbit cut lies in the caller's affine neighbourhood. -/
theorem orbitAffineNormCut_le [IsFinite G.s.left] (u : G.U.left)
    (W : G.U.left.affineOpens) (hW : G.t.left '' (G.s.left ⁻¹' {u}) ⊆ W) :
    (orbitAffineNormCut G N u W hW : G.U.left.Opens) ≤ W :=
  (affineNormCutOfSection_le_basicOpen G N W (orbitSection G u W hW)
    (orbitSection_spec G u W hW).2).trans (G.U.left.basicOpen_le _)

end AlgebraicGeometry.GroupoidScheme.AffineOpenConstruction

namespace AlgebraicGeometry.GroupoidScheme.AffineOpenConstruction

variable {S : Scheme.{u}} (G : GroupoidScheme S)
  [IsFiniteLocallyFree G.s.left] [IsFiniteLocallyFree G.t.left]

/-- The norm section `g = Norm_s(t♯f)` on the saturation complement of `W`.
The norm is constructed from the original finite local bases of the source morphism. -/
def finiteLocallyFreeNormSection (W : G.U.left.Opens) (f : Γ(G.U.left, W)) :
    Γ(G.U.left, invariantInterior G W) :=
  Scheme.finiteLocallyFreeNormApp G.s.left (invariantInterior G W) (targetSection G W f)

/-- The actual nonvanishing locus of the finite locally free norm section. -/
def finiteLocallyFreeNormCut (W : G.U.left.Opens) (f : Γ(G.U.left, W)) : G.U.left.Opens :=
  G.U.left.basicOpen (finiteLocallyFreeNormSection G W f)

/-- The invariant affine neighbourhood of 03JE. Finite prime avoidance supplies `f`;
the finite locally free norm supplies `g`. Restricting `g` to the already affine `D(f)`
gives an actual affine basic open before any norm-cut identification is used. -/
def invariantAffineNeighbourhood (x : G.U.left) (W : G.U.left.affineOpens)
    (hW : G.t.left '' (G.s.left ⁻¹' {x}) ⊆ W) : G.U.left.affineOpens :=
  let f := orbitSection G x W hW
  let g := G.U.left.presheaf.map (homOfLE (orbitSection_spec G x W hW).2).op
    (finiteLocallyFreeNormSection G W f)
  ⟨G.U.left.basicOpen g, (W.2.basicOpen f).basicOpen g⟩

/-- The resulting neighbourhood lies in the caller's affine open. -/
theorem invariantAffineNeighbourhood_le (x : G.U.left) (W : G.U.left.affineOpens)
    (hW : G.t.left '' (G.s.left ⁻¹' {x}) ⊆ W) :
    (invariantAffineNeighbourhood G x W hW : G.U.left.Opens) ≤ W :=
  (G.U.left.basicOpen_le _).trans (G.U.left.basicOpen_le _)

/-- The affine identification is obtained from two proved basic-open affineness results.
Neither a norm property nor an admitted affineness or invertibility certificate supplies data. -/
def invariantAffineNeighbourhoodPresentation (x : G.U.left) (W : G.U.left.affineOpens)
    (hW : G.t.left '' (G.s.left ⁻¹' {x}) ⊆ W) :
    Spec Γ(G.U.left, invariantAffineNeighbourhood G x W hW) ≅
      (invariantAffineNeighbourhood G x W hW : Scheme) :=
  (invariantAffineNeighbourhood G x W hW).2.isoSpec.symm

/-- The affine Spec chart into the object scheme. -/
def invariantAffineNeighbourhoodChart (x : G.U.left) (W : G.U.left.affineOpens)
    (hW : G.t.left '' (G.s.left ⁻¹' {x}) ⊆ W) :
    Spec Γ(G.U.left, invariantAffineNeighbourhood G x W hW) ⟶ G.U.left :=
  (invariantAffineNeighbourhoodPresentation G x W hW).hom ≫
    (invariantAffineNeighbourhood G x W hW).1.ι

end AlgebraicGeometry.GroupoidScheme.AffineOpenConstruction
