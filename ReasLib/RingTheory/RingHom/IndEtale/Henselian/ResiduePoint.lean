/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Henselian
public import ReasLib.RingTheory.RingHom.Fiber.ResidueLift
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.CategoryTheory.Presentable.ColimitPresentation
public import ReasLib.RingTheory.RingHom.IndEtale.Basic
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Ideal presentations of ind-etale residue-point lifts

The canonical lifting owner is `RingHom.IndEtale.existsUnique_lift`, whose
point is a `PrimeSpectrum` object and whose conclusion uses
`RingHom.IsResidueLift`.  This leaf keeps the useful ideal/residue-map view as
a neutral bridge for callers that already have a prime ideal and its residue
field map.  Its primary ideal statements use `RingHom.IndEtale`; explicit
`_ofRaw` companions retain arbitrary filtered-presentation universes.  It
does not introduce a second lifting principle.

@stack 08HR
-/

open IsLocalRing

universe u v w x y

namespace RingHom.IndEtale.ResiduePoint

variable {R : Type u} {A : Type v} {S : Type w}
variable [CommRing R] [CommRing A] [CommRing S]
variable [Algebra R A] [Algebra R S] [HenselianLocalRing S]

private theorem residueMap_eq_ofBijective
    (q : Ideal A) [q.IsPrime]
    (hq : q.under R = (maximalIdeal S).under R)
    (hκ : Function.Bijective
      (Ideal.ResidueField.map (q.under R) q (algebraMap R A) rfl))
    (f : A →ₐ[R] S) (hfq : q = Ideal.comap (f : A →+* S) (maximalIdeal S)) :
    Ideal.ResidueField.map q (maximalIdeal S) (f : A →+* S) hfq =
      (Ideal.ResidueField.map (q.under R) (maximalIdeal S) (algebraMap R S) hq).comp
        (RingEquiv.ofBijective
          (Ideal.ResidueField.map (q.under R) q (algebraMap R A) rfl) hκ).symm.toRingHom := by
  have hcomp :
      (Ideal.ResidueField.map q (maximalIdeal S) (f : A →+* S) hfq).comp
          (Ideal.ResidueField.map (q.under R) q (algebraMap R A) rfl) =
        Ideal.ResidueField.map (q.under R) (maximalIdeal S) (algebraMap R S) hq := by
    apply Ideal.ResidueField.ringHom_ext
    apply RingHom.ext
    intro r
    simp
  let e := RingEquiv.ofBijective
    (Ideal.ResidueField.map (q.under R) q (algebraMap R A) rfl) hκ
  apply RingHom.ext
  intro z
  obtain ⟨y, rfl⟩ := e.surjective z
  change Ideal.ResidueField.map q (maximalIdeal S) (f : A →+* S) hfq (e y) =
    Ideal.ResidueField.map (q.under R) (maximalIdeal S) (algebraMap R S) hq
      (e.symm (e y))
  rw [e.symm_apply_apply]
  exact RingHom.congr_fun hcomp y

end RingHom.IndEtale.ResiduePoint
