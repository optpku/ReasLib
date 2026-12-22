/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank

public import Mathlib.RingTheory.RingHom.PurelyInseparable
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import ReasLib.AlgebraicGeometry.Scheme.Etale.Neighborhood
public import ReasLib.AlgebraicGeometry.Scheme.Pullback.Opens
import Mathlib.RingTheory.Etale.QuasiFinite
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Local
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

/-!
# The rank-one locus of a finite étale morphism

The rank of a finite étale morphism is locally constant, so the locus where
it equals one is open in the target. The restriction over this open is an
isomorphism, giving a canonical identification of the inverse image with
the rank-one open itself.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Etale

/-- The actual rank-one locus, independent of a marked fibre or a point law. -/
noncomputable def rankOneOpen
    {X S : Scheme.{u}} (f : X ⟶ S) [IsFinite f] [Etale f] : S.Opens :=
  ⟨{s | f.finrank s = 1}, f.isLocallyConstant_finrank.isOpen_fiber 1⟩

/-- Rank one on this exact locus follows from membership, without a marked-point law. -/
theorem rankOne_isIso
    {X S : Scheme.{u}} (f : X ⟶ S) [IsFinite f] [Etale f] :
    IsIso (f ∣_ rankOneOpen f) := by
  apply (Scheme.Hom.isIso_iff_finrank_eq (f ∣_ rankOneOpen f)).2
  funext y
  change (f ∣_ rankOneOpen f).finrank y = 1
  rw [Scheme.Hom.finrank_of_isPullback
    (f ⁻¹ᵁ rankOneOpen f).ι (f ∣_ rankOneOpen f) f (rankOneOpen f).ι
    (AlgebraicGeometry.isPullback_morphismRestrict f (rankOneOpen f)).flip]
  exact y.property

/-- Both directions come from the proved native rank criterion on the actual locus. -/
noncomputable def rankOneIso
    {X S : Scheme.{u}} (f : X ⟶ S) [IsFinite f] [Etale f] :
    (f ⁻¹ᵁ rankOneOpen f).toScheme ≅ (rankOneOpen f).toScheme :=
  @asIso _ _ _ _ (f ∣_ rankOneOpen f) (rankOne_isIso f)

end AlgebraicGeometry.Etale

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
