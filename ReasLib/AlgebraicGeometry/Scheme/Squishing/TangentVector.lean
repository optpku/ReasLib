/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

-- The local section calculations use the concrete units-sheaf representation.
import all ReasLib.Algebra.Category.Ring.Sheaf.Units
public import Mathlib.Algebra.DualNumber
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import ReasLib.AlgebraicGeometry.Scheme.Squishing.TangentMaps

/-!
# Dual-number units in tangent-vector squishing

For a field `k`, the logarithmic derivative of a dual-number unit
`a + b ε` is `b / a`. The theorem `dualNumberDlog_mul` shows that this
ratio takes multiplication of units to addition in `k`. The file also
establishes local facts about sections and restrictions of skyscraper
sheaves used in the tangent-vector setting.
-/

open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace
open TopCat.Sheaf
open TopCat.Sheaf.Skyscraper
open scoped AlgebraicGeometry DualNumber

universe u

@[expose] public section

noncomputable section

namespace AlgebraicGeometry

namespace SquishesTangentVector

end SquishesTangentVector

/-- The dual-number logarithmic derivative is additive after multiplying units. -/
theorem dualNumberDlog_mul {k : Type u} [Field k]
    (u v : (DualNumber k)ˣ) :
    dualNumberDlog (u * v) = dualNumberDlog u + dualNumberDlog v := by
  have hu : u.val.fst ≠ 0 :=
    (TrivSqZeroExt.isUnit_iff_isUnit_fst.mp u.isUnit).ne_zero
  have hv : v.val.fst ≠ 0 :=
    (TrivSqZeroExt.isUnit_iff_isUnit_fst.mp v.isUnit).ne_zero
  simp only [dualNumberDlog, Units.val_mul, TrivSqZeroExt.snd_mul,
    TrivSqZeroExt.fst_mul, op_smul_eq_smul, smul_eq_mul]
  rw [div_add_div _ _ hu hv]
  congr 1
  simp only [mul_comm, add_comm]

private theorem pointRingSheaf_restriction_isIso (X : Scheme.{u}) (p : X) (R : Type u) [CommRing R]
    (V : X.Opens) (hx : p ∈ V) :
    IsIso ((pointRingSheaf X p R).1.map
      (homOfLE le_top : V ⟶ ⊤).op) := by
  classical
  change IsIso ((skyscraperPresheaf p (CommRingCat.of R)).map _)
  dsimp only [skyscraperPresheaf]
  simp only [hx, ↓reduceDIte]
  infer_instance

private theorem dualNumberTopSection_unit_val {k : Type u} [Field k] (X : Scheme.{u}) (p : X)
    (u : (DualNumber k)ˣ) :
    (Units.map (eqToHom (pointRingSheaf_top_eq X p)).hom.toMonoidHom u).val =
      dualNumberTopSection X p u.val := by
  have h : (forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u}).map
      (eqToHom (@pointRingSheaf_top_eq (DualNumber k)
        TrivSqZeroExt.commRing X p)) =
      eqToHom (@pointRingSheaf_top_additive_eq (DualNumber k)
        TrivSqZeroExt.commRing X p) := by
    exact eqToHom_map _ _
  exact congrArg (fun g => g.hom u.val) h

private theorem pointRingSheaf_sections_subsingleton_of_not_mem
    (X : Scheme.{u}) (p : X) (R : Type u) [CommRing R]
    (V : X.Opens) (hx : p ∉ V) :
    Subsingleton ((additiveSheaf
      (pointRingSheaf X p R)).1.obj (Opposite.op V)) := by
  classical
  change Subsingleton ((if p ∈ V then CommRingCat.of R else ⊤_ CommRingCat) : CommRingCat)
  rw [ite_eq_right hx]
  exact CommRingCat.subsingleton_of_isTerminal CategoryTheory.Limits.terminalIsTerminal

end AlgebraicGeometry

end
