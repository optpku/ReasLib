/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Algebra/Homology/SpectralSequence/EdgeStep.lean
Adapted from Joël Riou’s work in mathlib#25848, revision 2f4d873c95.
Copyright (c) 2025 Joël Riou. Released under the Apache 2.0 license.
-/

module

public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Mathlib.Data.Set.Defs

/-!
# Edge maps of a spectral sequence

At a position `pq` with vanishing incoming differential on page `r`, the next page
identifies with the cycles. The map `edgeMonoStep` includes them into the current page.
Dually, if the outgoing differential vanishes, `edgeEpiStep` projects onto the opcycles.
The two maps are inverse when both differentials vanish.

In the notation of Stacks 011N, these maps express the inclusion
`Z_{r+1}/B_r ⟶ Z_r/B_r` and the quotient `Z_r/B_r ⟶ Z_r/B_{r+1}`.
The short complexes below record their exactness. The comparison lemmas describe
these maps for any choice of left or right homology data.
-/

@[expose] public section

namespace CategoryTheory

open Category Limits

variable {C : Type*} [Category* C] [Abelian C]
  {ι : Type*} {c : ℤ → ComplexShape ι} {r₀ : ℤ}

namespace SpectralSequence

variable (E E' : SpectralSequence C c r₀)

/-- This means that the differential to an object E_r^{p,q} is zero (both r and (p,q) fixed) -/
class HasEdgeMonoAt (pq : ι) (r : ℤ) : Prop where
  /-- the page `r` exists -/
  le : r₀ ≤ r := by lia
  /-- every differential into `pq` on the page `r` vanishes -/
  zero (pq' : ι) : (E.page r).d pq' pq = 0

/-- The differentials into `pq` on the page `r` vanish when `E.HasEdgeMonoAt pq r`. -/
@[simp]
lemma d_eq_zero_of_hasEdgeMonoAt (pq' pq : ι) (r : ℤ) [hIn : E.HasEdgeMonoAt pq r] :
    (E.page r hIn.le).d pq' pq = 0 :=
  HasEdgeMonoAt.zero _

/-- The monomorphism `E_{r'}^{pq} ⟶ E_r^{pq}` (`r' = r + 1`) when the differentials into `pq`
on the page `r` vanish: `E_{r'}^{pq} ≅ H_r^{pq} ≅ Z_r^{pq} ⟶ E_r^{pq}`. -/
noncomputable def edgeMonoStep (pq : ι) (r r' : ℤ) [hIn : E.HasEdgeMonoAt pq r]
    (hrr' : r + 1 = r' := by lia) :
  (E.page r' (by have := hIn.le; lia)).X pq ⟶
    (E.page r hIn.le).X pq :=
  (E.iso r r' pq hrr' hIn.le).inv ≫
    ((E.page r hIn.le).isoHomologyπ _ pq rfl (by simp)).inv ≫
    (E.page r hIn.le).iCycles pq

/-- `E.edgeMonoStep pq r r'` is a monomorphism. -/
instance (pq : ι) (r r' : ℤ) (hrr' : r + 1 = r') [hIn : E.HasEdgeMonoAt pq r] :
    Mono (E.edgeMonoStep pq r r' hrr') := by
  dsimp [edgeMonoStep]
  infer_instance

/-- `E.edgeMonoStep pq r r'` followed by a differential out of `pq` vanishes. -/
@[reassoc (attr := simp)]
lemma edgeMonoStep_comp_d (pq pq' : ι) (r r' : ℤ)
    (hrr' : r + 1 = r' := by lia)
    [hIn : E.HasEdgeMonoAt pq r] :
    E.edgeMonoStep pq r r' hrr' ≫ (E.page r hIn.le).d pq pq' = 0 := by
  simp [edgeMonoStep]

/-- `E.edgeMonoStep pq r r'` composed with `E.iso r r' pq` is the inclusion of cycles. -/
@[reassoc (attr := simp)]
lemma iso_hom_comp_edgeMonoStep (pq : ι) (r r' : ℤ) [hIn : E.HasEdgeMonoAt pq r]
    (hrr' : r + 1 = r' := by lia) :
    (E.iso r r' pq hrr' hIn.le).hom ≫ E.edgeMonoStep pq r r' =
      ((E.page r hIn.le).isoHomologyπ _ pq rfl (by simp)).inv ≫
        (E.page r hIn.le).iCycles pq := by
  simp [edgeMonoStep]

/-- The short complex `E_{r'}^{pq} ⟶ E_r^{pq} ⟶ E_r^{pq'}` (`r' = r + 1`) given by
`E.edgeMonoStep pq r r'` and the differential `d pq pq'` of the page `r`. -/
@[implicit_reducible, simps]
noncomputable def edgeMonoStepShortComplex (pq pq' : ι) (r r' : ℤ) [hIn : E.HasEdgeMonoAt pq r]
    (hr' : r + 1 = r' := by lia) : ShortComplex C :=
  ShortComplex.mk _ _ (E.edgeMonoStep_comp_d pq pq' r r')

/-- The short complex `E_{r'}^{pq} ⟶ E_r^{pq} ⟶ E_r^{pq'}` is exact when `pq'` is the
target of the differential out of `pq`: `E_{r'}^{pq}` is the kernel of `d pq pq'`. -/
lemma edgeMonoStepShortComplex_exact (pq pq' : ι) (r r' : ℤ) [hIn : E.HasEdgeMonoAt pq r]
    (hpq' : (c r).next pq = pq')
    (hrr' : r + 1 = r' := by lia) :
    (E.edgeMonoStepShortComplex pq pq' r r' hrr').Exact := by
  have : IsLimit (KernelFork.ofι (E.edgeMonoStep pq r r' hrr')
      (E.edgeMonoStep_comp_d pq pq' r r' hrr')) :=
    IsLimit.ofIsoLimit ((E.page r hIn.le).cyclesIsKernel pq pq' hpq')
      (Fork.ext (((E.page r hIn.le).isoHomologyπ _ pq rfl (by simp))
        ≪≫ E.iso r r' pq hrr' hIn.le) (by simp))
  exact ShortComplex.exact_of_f_is_kernel _ this

/-- This means that the differential from an object E_r^{p,q} is zero (both r and (p,q) fixed) -/
class HasEdgeEpiAt (pq : ι) (r : ℤ) : Prop where
  /-- the page `r` exists -/
  le : r₀ ≤ r := by lia
  /-- every differential out of `pq` on the page `r` vanishes -/
  zero (pq' : ι) : (E.page r).d pq pq' = 0

/-- The differentials out of `pq` on the page `r` vanish when `E.HasEdgeEpiAt pq r`. -/
@[simp]
lemma d_eq_zero_of_hasEdgeEpiAt (pq pq' : ι) (r : ℤ) [hOut : E.HasEdgeEpiAt pq r] :
    (E.page r hOut.le).d pq pq' = 0 :=
  HasEdgeEpiAt.zero _

/-- The epimorphism `E_r^{pq} ⟶ E_{r'}^{pq}` (`r' = r + 1`) when the differentials out of `pq`
on the page `r` vanish: `E_r^{pq} ⟶ E_r^{pq}/B_r^{pq} ≅ H_r^{pq} ≅ E_{r'}^{pq}`. -/
noncomputable def edgeEpiStep (pq : ι) (r r' : ℤ) [hOut : E.HasEdgeEpiAt pq r]
    (hrr' : r + 1 = r' := by lia) :
  (E.page r hOut.le).X pq ⟶ (E.page r'
    (by have := hOut.le; lia)).X pq :=
    (E.page r hOut.le).pOpcycles pq ≫
      ((E.page r hOut.le).isoHomologyι pq _ rfl (by simp)).inv ≫
      (E.iso r r' pq hrr' hOut.le).hom

/-- `E.edgeEpiStep pq r r'` is an epimorphism. -/
instance (pq : ι) (r r' : ℤ) (hrr' : r + 1 = r') [hOut : E.HasEdgeEpiAt pq r] :
    Epi (E.edgeEpiStep pq r r' hrr') := by
  dsimp [edgeEpiStep]
  infer_instance

/-- A differential into `pq'` followed by `E.edgeEpiStep pq' r r'` vanishes. -/
@[reassoc (attr := simp)]
lemma d_comp_edgeEpiStep (pq pq' : ι) (r r' : ℤ) [hOut : E.HasEdgeEpiAt pq' r]
    (hrr' : r + 1 = r' := by lia) :
    (E.page r hOut.le).d pq pq' ≫ E.edgeEpiStep pq' r r' hrr' = 0 := by
  simp [edgeEpiStep]

/-- `E.edgeEpiStep pq r r'` composed with the inverse of `E.iso r r' pq` is the projection
to opcycles. -/
@[reassoc (attr := simp)]
lemma edgeEpiStep_comp_iso_inv (pq : ι) (r r' : ℤ) [hOut : E.HasEdgeEpiAt pq r]
    (hrr' : r + 1 = r' := by lia) :
    E.edgeEpiStep pq r r' hrr' ≫ (E.iso r r' pq hrr' hOut.le).inv =
      (E.page r hOut.le).pOpcycles pq ≫
        ((E.page r hOut.le).isoHomologyι pq _ rfl (by simp)).inv := by
  simp [edgeEpiStep]

/-- The short complex `E_r^{pq} ⟶ E_r^{pq'} ⟶ E_{r'}^{pq'}` (`r' = r + 1`) given by the
differential `d pq pq'` of the page `r` and `E.edgeEpiStep pq' r r'`. -/
@[implicit_reducible, simps]
noncomputable def edgeEpiStepShortComplex (pq pq' : ι) (r r' : ℤ) [hOut : E.HasEdgeEpiAt pq' r]
    (hrr' : r + 1 = r' := by lia) : ShortComplex C :=
  ShortComplex.mk _ _ (E.d_comp_edgeEpiStep pq pq' r r' hrr')

/-- The short complex `E_r^{pq} ⟶ E_r^{pq'} ⟶ E_{r'}^{pq'}` is exact when `pq` is the
source of the differential into `pq'`: `E_{r'}^{pq'}` is the cokernel of `d pq pq'`. -/
lemma edgeEpiStepShortComplex_exact (pq pq' : ι) (r r' : ℤ) [hOut : E.HasEdgeEpiAt pq' r]
    (hpq' : (c r).prev pq' = pq) (hrr' : r + 1 = r' := by lia) :
    (E.edgeEpiStepShortComplex pq pq' r r' hrr').Exact := by
  have : IsColimit (CokernelCofork.ofπ (E.edgeEpiStep pq' r r' hrr')
      (E.d_comp_edgeEpiStep pq pq' r r' hrr')) :=
    IsColimit.ofIsoColimit
      ((E.page r hOut.le).opcyclesIsCokernel pq pq' hpq')
      (Cofork.ext (((E.page r hOut.le).isoHomologyι pq' _ rfl
        (by simp)).symm ≪≫ E.iso r r' pq' hrr' hOut.le)
        (by simp [edgeEpiStep]))
  exact ShortComplex.exact_of_g_is_cokernel _ this

/-- `E.edgeMonoStep` followed by `E.edgeEpiStep` is the identity. -/
@[reassoc (attr := simp)]
lemma edgeMonoStep_edgeEpiStep (pq : ι) (r r' : ℤ) [hIn : E.HasEdgeMonoAt pq r] [hOut : E.HasEdgeEpiAt pq r]
    (hrr' : r + 1 = r' := by lia) :
        E.edgeMonoStep pq r r' hrr' ≫ E.edgeEpiStep pq r r' hrr' = 𝟙 _ := by
  simp [edgeMonoStep, edgeEpiStep, assoc,
    ← (E.page r hOut.le).homology_π_ι_assoc pq,
    HomologicalComplex.isoHomologyι_hom_inv_id_assoc,
    HomologicalComplex.isoHomologyπ_inv_hom_id_assoc, Iso.inv_hom_id]

/-- `E.edgeEpiStep` followed by `E.edgeMonoStep` is the identity. -/
@[reassoc (attr := simp)]
lemma edgeEpiStep_edgeMonoStep (pq : ι) (r r' : ℤ) [hIn : E.HasEdgeMonoAt pq r] [hOut : E.HasEdgeEpiAt pq r]
    (hrr' : r + 1 = r' := by lia) :
    E.edgeEpiStep pq r r' hrr' ≫ E.edgeMonoStep pq r r' hrr' = 𝟙 _ := by
  have := hOut.le
  simp [edgeEpiStep, edgeMonoStep,
    ← cancel_mono ((E.page r).isoHomologyπ _ pq rfl (by simp)).hom,
    ← cancel_mono ((E.page r).isoHomologyι pq _ rfl (by simp)).hom,
    ← cancel_mono ((E.page r).iCyclesIso pq _ rfl (by simp)).inv,
    HomologicalComplex.iCyclesIso_hom_inv_id, comp_id, id_comp,
    HomologicalComplex.isoHomologyπ_hom, HomologicalComplex.isoHomologyπ_inv_hom_id,
    HomologicalComplex.isoHomologyι_hom, HomologicalComplex.isoHomologyι_inv_hom_id,
    HomologicalComplex.homology_π_ι, HomologicalComplex.iCyclesIso_inv_hom_id_assoc,
    assoc, Iso.hom_inv_id_assoc]

section

variable (r r' : ℤ) (pq pq' pq'' : ι)
  (hpq : (c r).prev pq' = pq) (hpq'' : (c r).next pq' = pq'')
  {hr : r₀ ≤ r}
  (left : ((E.page r hr).sc' pq pq' pq'').LeftHomologyData)
  (right : ((E.page r hr).sc' pq pq' pq'').RightHomologyData)

/-- `left.i` factors through `cyclesIsoSc'` and the inclusion of cycles. -/
private lemma leftHomologyData_i_eq :
    left.i = left.cyclesIso.inv ≫
      ((E.page r hr).cyclesIsoSc' pq pq' pq'' hpq hpq'').inv ≫ (E.page r hr).iCycles pq' := by
  rw [HomologicalComplex.cyclesIsoSc'_inv_iCycles]
  exact left.cyclesIso_inv_comp_iCycles.symm

/-- `right.p` factors through the projection to opcycles and `opcyclesIsoSc'`. -/
private lemma rightHomologyData_p_eq :
    right.p = (E.page r hr).pOpcycles pq' ≫
      ((E.page r hr).opcyclesIsoSc' pq pq' pq'' hpq hpq'').hom ≫ right.opcyclesIso.hom := by
  rw [HomologicalComplex.pOpcycles_opcyclesIsoSc'_hom_assoc]
  exact right.pOpcycles_comp_opcyclesIso_hom.symm

/-- Through a left homology data of `E_r^{pq} ⟶ E_r^{pq'} ⟶ E_r^{pq''}`, `E.edgeMonoStep`
is the inclusion of cycles. -/
@[reassoc]
lemma leftHomologyData_π_edgeMonoStep_compatibility [hIn : E.HasEdgeMonoAt pq' r]
    (hrr' : r + 1 = r' := by lia) :
    left.π ≫ left.homologyIso.inv ≫ ((E.page r).homologyIsoSc' _ _ _ hpq hpq'').inv ≫
      (E.iso r r' pq' hrr').hom ≫ E.edgeMonoStep pq' r r' hrr' = left.i := by
  rw [E.leftHomologyData_i_eq r pq pq' pq'' hpq hpq'' left]
  simp [iso_hom_comp_edgeMonoStep,
    ShortComplex.LeftHomologyData.π_comp_homologyIso_inv_assoc,
    HomologicalComplex.π_homologyIsoSc'_inv_assoc,
    HomologicalComplex.isoHomologyπ_hom_inv_id_assoc]

/-- Through a right homology data of `E_r^{pq} ⟶ E_r^{pq'} ⟶ E_r^{pq''}`, `E.edgeMonoStep`
followed by the projection to opcycles is the inclusion of the homology. -/
@[simp]
lemma rightHomologyData_p_edgeMonoStep_compatibility [hIn : E.HasEdgeMonoAt pq' r]
    (hrr' : r + 1 = r' := by lia) :
      E.edgeMonoStep pq' r r' hrr' ≫ right.p =
       (E.iso r r' pq' hrr' hr).inv ≫ ((E.page r).homologyIsoSc' _ _ _ hpq hpq'').hom ≫
       right.homologyIso.hom ≫ right.ι := by
  rw [E.rightHomologyData_p_eq r pq pq' pq'' hpq hpq'' right]
  simp only [edgeMonoStep, assoc, ShortComplex.RightHomologyData.homologyIso_hom_comp_ι,
    HomologicalComplex.homologyIsoSc'_hom_ι_assoc]
  rw [← HomologicalComplex.homology_π_ι_assoc, HomologicalComplex.isoHomologyπ_inv_hom_id_assoc]

/-- Through a left homology data of `E_r^{pq} ⟶ E_r^{pq'} ⟶ E_r^{pq''}`, the inclusion of
cycles followed by `E.edgeEpiStep` is the projection to the homology. -/
@[simp]
lemma leftHomologyData_i_edgeEpiStep_compatibility [hOut : E.HasEdgeEpiAt pq' r]
    (hrr' : r + 1 = r' := by lia) :
    left.i ≫ E.edgeEpiStep pq' r r' hrr' =
      left.π ≫ left.homologyIso.inv ≫ ((E.page r).homologyIsoSc' _ _ _ hpq hpq'').inv ≫
        (E.iso r r' pq' hrr' hr).hom := by
  calc left.i ≫ E.edgeEpiStep pq' r r' hrr'
      = (left.cyclesIso.inv ≫ ((E.page r hr).cyclesIsoSc' pq pq' pq'' hpq hpq'').inv ≫
          (E.page r hr).iCycles pq') ≫ E.edgeEpiStep pq' r r' hrr' :=
        eq_whisker (E.leftHomologyData_i_eq r pq pq' pq'' hpq hpq'' left) _
    _ = _ := by
      simp only [edgeEpiStep, assoc, ShortComplex.LeftHomologyData.π_comp_homologyIso_inv_assoc,
        HomologicalComplex.π_homologyIsoSc'_inv_assoc]
      rw [← HomologicalComplex.homology_π_ι_assoc, HomologicalComplex.isoHomologyι_hom_inv_id_assoc]

/-- Through a right homology data of `E_r^{pq} ⟶ E_r^{pq'} ⟶ E_r^{pq''}`, `E.edgeEpiStep`
is the projection to opcycles. -/
@[reassoc]
lemma rightHomologyData_ι_edgeEpiStep_compatibility [hOut : E.HasEdgeEpiAt pq' r]
      (hrr' : r + 1 = r' := by lia) :
    E.edgeEpiStep pq' r r' hrr' ≫ (E.iso r r' pq' hrr' hr).inv ≫
      ((E.page r).homologyIsoSc' _ _ _ hpq hpq'').hom ≫
        right.homologyIso.hom ≫ right.ι = right.p := by
  rw [E.rightHomologyData_p_eq r pq pq' pq'' hpq hpq'' right]
  simp [edgeEpiStep_comp_iso_inv_assoc,
    ShortComplex.RightHomologyData.homologyIso_hom_comp_ι,
    HomologicalComplex.homologyIsoSc'_hom_ι_assoc,
    HomologicalComplex.isoHomologyι_inv_hom_id_assoc]

end

/-- The set of pages `r` from which all differentials into `pq` vanish. -/
def hasEdgeMonoSet (pq : ι) : Set ℤ  :=
  {r | r₀ ≤ r ∧ ∀ (r' : ℤ) (_ : r ≤ r'), E.HasEdgeMonoAt pq r'}

/-- The set of pages `r` from which all differentials out of `pq` vanish. -/
def hasEdgeEpiSet (pq : ι) : Set ℤ :=
  {r | r₀ ≤ r ∧ ∀ (r' : ℤ) (_ : r ≤ r'), E.HasEdgeEpiAt pq r'}

section

variable {E E'}

/-- If a morphism of spectral sequences is an isomorphism on the page `r`, it is an isomorphism
on the page `r + 1`. -/
lemma isIso_hom_succ (f : E ⟶ E') (r : ℤ) {hr : r₀ ≤ r}
    (hf : IsIso (f.hom r hr)) : IsIso (f.hom (r + 1)) := by
  have : ∀ (pq : ι), IsIso ((f.hom (r + 1)).f pq) := fun pq =>
    IsIso.of_isIso_fac_left (Hom.comm f r (r + 1) pq).symm
  apply HomologicalComplex.Hom.isIso_of_components

/-- If a morphism of spectral sequences is an isomorphism on the page `r`, it is an isomorphism
on every page `r' ≥ r`. -/
lemma isIso_hom_of_GE (f : E ⟶ E') (r r' : ℤ) (hrr' : r ≤ r') {hr : r₀ ≤ r}
    (hf : IsIso (f.hom r hr)) : IsIso (f.hom r') := by
  obtain ⟨k, hk⟩ := Int.le.dest hrr'
  revert r' hrr'
  induction k with
  | zero =>
    intro r' _ hrr'
    obtain rfl : r = r' := by lia
    exact hf
  | succ k hk =>
    intro r' _ hrr'
    obtain rfl : r' = (r + k) + 1 := by omega
    exact isIso_hom_succ f (r + k) (hk (r + k) (by lia) (by rfl))

end

end SpectralSequence

end CategoryTheory
