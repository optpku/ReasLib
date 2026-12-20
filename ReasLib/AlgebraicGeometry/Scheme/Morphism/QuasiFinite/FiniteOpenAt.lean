/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import ReasLib.AlgebraicGeometry.Scheme.Pullback.SelectedResidue
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite.AffineFiniteOpen

/-!
# A selected finite open after an elementary étale neighbourhood

The fibre assertion in this module concerns ordinary underlying points.
The residue equivalence records the inverse of the actual first projection.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.QuasiFinite.FiniteOpenAt

variable {X S : Scheme.{u}}

/-- Selected finite-open data at one point, with the canonical residue inverse. -/
structure Data (f : X ⟶ S) (x : X) where
  N : EtaleNeighborhood.Elementary S (f x)
  V : (pullback f N.obj.toEtale.hom).Opens
  v : V
  finite : IsFinite (V.ι ≫ pullback.snd _ _)
  p_point : (V.ι ≫ pullback.snd _ _) v = N.obj.point
  q_point : (V.ι ≫ pullback.fst _ _) v = x
  singleton : ∀ w : V, (V.ι ≫ pullback.snd _ _) w = N.obj.point ↔ w = v
  residueEquiv : V.toScheme.residueField v ≃+* X.residueField x
  residueEquiv_symm : CommRingCat.ofHom residueEquiv.symm.toRingHom =
    (X.residueFieldCongr q_point).inv ≫ (V.ι ≫ pullback.fst _ _).residueFieldMap v

namespace Data

/-- The finite morphism to the chosen neighbourhood. -/
abbrev p {f : X ⟶ S} {x : X} (D : Data f x) :=
  D.V.ι ≫ pullback.snd f D.N.obj.toEtale.hom

/-- The morphism to the original source. -/
abbrev q {f : X ⟶ S} {x : X} (D : Data f x) :=
  D.V.ι ≫ pullback.fst f D.N.obj.toEtale.hom

end Data

/-- The action extracted from the actual morphism by `Spec.preimage` is finite type.
This is a scoped lemma, rather than a new algebra structure or a global instance. -/
theorem finiteType_preimage {R A : CommRingCat.{u}} (h : Spec A ⟶ Spec R)
    [LocallyOfFiniteType h] :
    @Algebra.FiniteType R A _ _ (AlgebraicGeometry.Spec.preimage h).hom.toAlgebra := by
  change (AlgebraicGeometry.Spec.preimage h).hom.FiniteType
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
    (φ := AlgebraicGeometry.Spec.preimage h)).mp
  simpa only [AlgebraicGeometry.Spec.map_preimage] using
    (inferInstance : LocallyOfFiniteType h)

/-- The same exact action is quasi-finite, by the native affine criterion. -/
theorem quasiFinite_preimage {R A : CommRingCat.{u}} (h : Spec A ⟶ Spec R)
    [LocallyQuasiFinite h] :
    @Algebra.QuasiFinite R A _ _ (AlgebraicGeometry.Spec.preimage h).hom.toAlgebra := by
  change (AlgebraicGeometry.Spec.preimage h).hom.QuasiFinite
  apply (HasRingHomProperty.Spec_iff (P := @LocallyQuasiFinite)
    (φ := AlgebraicGeometry.Spec.preimage h)).mp
  simpa only [AlgebraicGeometry.Spec.map_preimage] using
    (inferInstance : LocallyQuasiFinite h)

/-- The compatible residue homomorphism for an actual open chart of the base. -/
def chartResidueHom {U : Scheme.{u}} (f : X ⟶ S) (x : X) (j : U ⟶ S)
    [IsOpenImmersion j] (p : U) (hp : j p = f x) :
    U.residueField p →+* X.residueField x :=
  ((asIso (j.residueFieldMap p)).inv ≫ (S.residueFieldCongr hp).hom ≫
    f.residueFieldMap x).hom

/-- The residue homomorphism of the base chart gives its actual compatible Spec square. -/
theorem chartResidueHom_square {U : Scheme.{u}} (f : X ⟶ S) (x : X) (j : U ⟶ S)
    [IsOpenImmersion j] (p : U) (hp : j p = f x) :
    (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (chartResidueHom f x j p hp)) ≫
      U.fromSpecResidueField p) ≫ j = X.fromSpecResidueField x ≫ f := by
  have hj : AlgebraicGeometry.Spec.map (asIso (j.residueFieldMap p)).inv ≫
      U.fromSpecResidueField p ≫ j = S.fromSpecResidueField (j p) := by
    rw [← j.SpecMap_residueFieldMap_fromSpecResidueField p,
      ← AlgebraicGeometry.Spec.map_comp_assoc]
    simp
  change (AlgebraicGeometry.Spec.map
      ((asIso (j.residueFieldMap p)).inv ≫ (S.residueFieldCongr hp).hom ≫
        f.residueFieldMap x) ≫ U.fromSpecResidueField p) ≫ j = _
  simp only [AlgebraicGeometry.Spec.map_comp, Category.assoc]
  rw [hj, Scheme.residueFieldCongr_fromSpecResidueField]
  exact f.SpecMap_residueFieldMap_fromSpecResidueField x

end AlgebraicGeometry.Scheme.QuasiFinite.FiniteOpenAt
