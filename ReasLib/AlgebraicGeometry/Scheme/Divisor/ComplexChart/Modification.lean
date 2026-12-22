/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.LocallyPrincipal
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta.Int.DeterminantalIdeal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Module
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Weak
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.AffinePullback.Ambient
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Complex.Perfect
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.OpenComplement
import Mathlib.Data.Int.Interval

/-!
# Modifications of divisor complex charts

The imports bring together blowups, pullbacks of divisor complex charts, and open
complements of ideal sheaves. The file proves an auxiliary Fitting ideal calculation
for these constructions: every Fitting ideal of a zero module is the unit ideal.
For a presentation of the zero module, the kernel is the entire free module, so the
minors defining each Fitting ideal include an identity minor.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

namespace DivisorComplexChart

private theorem fittingIdeal_eq_top_of_subsingleton (R N : Type u) [CommRing R]
    [AddCommGroup N] [Module R N] [Subsingleton N] (k : ℕ) :
    fittingIdeal R N k = ⊤ := by
  classical
  by_cases hR : Subsingleton R
  · letI := hR
    exact Subsingleton.elim _ _
  · letI : Nontrivial R := not_subsingleton_iff_nontrivial.mp hR
    apply top_unique
    refine le_sInf ?_
    rintro J ⟨⟨n, π, hπ⟩, rfl⟩
    apply ((Ideal.eq_top_iff_one _).mpr ?_).ge
    change 1 ∈ Matrix.minorIdeal (n - k)
      (fun a b ↦ b.1 a : Matrix (Fin n) (LinearMap.ker π) R)
    let e : Fin (n - k) ↪ Fin n := Fin.castLEEmb (Nat.sub_le n k)
    let v : Fin (n - k) ↪ LinearMap.ker π :=
      { toFun := fun j ↦ ⟨Pi.single (e j) 1, by exact Subsingleton.elim _ _⟩
        inj' := by
          intro a b hab
          by_contra hne
          have h := congrArg (fun x : LinearMap.ker π ↦ x.1 (e a)) hab
          simp [e.injective.eq_iff, hne] at h }
    have hv : (fun a b : Fin (n - k) ↦ (v b).1 (e a)) =
        (1 : Matrix (Fin (n - k)) (Fin (n - k)) R) := by
      ext a b
      simp [v, Pi.single_apply, e.injective.eq_iff, Matrix.one_apply]
    have hm :
        Matrix.det (Matrix.submatrix
          (fun a b ↦ b.1 a : Matrix (Fin n) (LinearMap.ker π) R) e v) ∈
          Matrix.minorIdeal (n - k) (fun a b ↦ b.1 a : Matrix (Fin n) (LinearMap.ker π) R) :=
      Ideal.subset_span ⟨(e, v), rfl⟩
    change Matrix.det (fun a b : Fin (n - k) ↦ (v b).1 (e a)) ∈ _ at hm
    simpa only [hv, Matrix.det_one] using hm

end DivisorComplexChart

namespace IsGoodTripleModification

end IsGoodTripleModification

namespace IsGoodTripleModification

end IsGoodTripleModification

end AlgebraicGeometry.Scheme
