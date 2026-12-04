module

public import ReasLib.Geometry.Convex.Cone.SignedHull
public import ReasLib.Analysis.Convex.HeightGap
public import ReasLib.Analysis.Convex.FunctionClosure
public import ReasLib.Analysis.Convex.Conjugate.Affine
public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace.Blocks.DotProduct
public import ReasLib.Analysis.Convex.ConstrainedOptimality
import Mathlib.Tactic.Linarith

@[expose] public section

open scoped BigOperators

namespace ConstrainedMinimum

/-- Append the height and balance coordinates to the base vector, in that order. -/
noncomputable def packing (n : ℕ) :
    (((Fin n → ℝ) × ℝ) × ℝ) ≃ₗ[ℝ] (Fin (n + 2) → ℝ) :=
  ((prodLinearEquiv_append_coord n).prodCongr (LinearEquiv.refl ℝ ℝ)).trans
    (prodLinearEquiv_append_coord (n + 1))

/-- Packing a base vector, height and balance evaluates the two successive append maps. -/
theorem packing_apply {n : ℕ} (x : Fin n → ℝ) (r t : ℝ) :
    packing n ((x, r), t) =
      prodLinearEquiv_append_coord (n + 1) (prodLinearEquiv_append_coord n (x, r), t) :=
  rfl

/-- The separator generators pack the upper epigraph with balance `1` and the
negated restricted lower cylinder with balance `-1`. -/
noncomputable def separatorGenerators {n : ℕ} (h : (Fin n → ℝ) → EReal)
    (C : Set (Fin n → ℝ)) : Set (Fin (n + 2) → ℝ) :=
  ConvexCone.signedGenerators (packing n) (epigraph Set.univ h)
    (Set.restrictedLowerCylinder h C)

/-- Pack a vertical displacement with zero base and zero balance. -/
noncomputable def packedVertical {n : ℕ} (δ : ℝ) : Fin (n + 2) → ℝ :=
  packing n ((0, δ), 0)

private theorem restrictedInf_eq {n : ℕ} {h : (Fin n → ℝ) → EReal}
    {C : Set (Fin n → ℝ)} (α : ℝ) {xBar : Fin n → ℝ} (hxBarC : xBar ∈ C)
    (hα_lower : ∀ x ∈ C, (α : EReal) ≤ h x) (hxBar : h xBar = (α : EReal)) :
    (⨅ x : C, h x) = (α : EReal) :=
  le_antisymm ((iInf_le (fun x : C ↦ h x) ⟨xBar, hxBarC⟩).trans_eq hxBar)
    (le_iInf fun x ↦ hα_lower x x.property)

private theorem cylinder_eq {n : ℕ} {h : (Fin n → ℝ) → EReal}
    {C : Set (Fin n → ℝ)} (α : ℝ) {xBar : Fin n → ℝ} (hxBarC : xBar ∈ C)
    (hα_lower : ∀ x ∈ C, (α : EReal) ≤ h x) (hxBar : h xBar = (α : EReal)) :
    Set.restrictedLowerCylinder h C = C ×ˢ Set.Iic α := by
  ext p
  simp [Set.mem_restrictedLowerCylinder, restrictedInf_eq α hxBarC hα_lower hxBar]

private theorem contact_mem_epigraph {n : ℕ} {h : (Fin n → ℝ) → EReal}
    (α : ℝ) {xBar : Fin n → ℝ} (hxBar : h xBar = (α : EReal)) :
    (xBar, α) ∈ epigraph Set.univ h :=
  mem_epigraph_univ_iff.mpr hxBar.le

private theorem contact_mem_cylinder {n : ℕ} {h : (Fin n → ℝ) → EReal}
    {C : Set (Fin n → ℝ)} (α : ℝ) {xBar : Fin n → ℝ} (hxBarC : xBar ∈ C)
    (hα_lower : ∀ x ∈ C, (α : EReal) ≤ h x) (hxBar : h xBar = (α : EReal)) :
    (xBar, α) ∈ Set.restrictedLowerCylinder h C := by
  rw [cylinder_eq α hxBarC hα_lower hxBar]
  exact ⟨hxBarC, Set.mem_Iic.mpr le_rfl⟩

private theorem fiber_height_order {n : ℕ} {h : (Fin n → ℝ) → EReal}
    {C : Set (Fin n → ℝ)} (α : ℝ) {xBar : Fin n → ℝ} (hxBarC : xBar ∈ C)
    (hα_lower : ∀ x ∈ C, (α : EReal) ≤ h x) (hxBar : h xBar = (α : EReal)) :
    ∀ p ∈ epigraph Set.univ h, ∀ q ∈ Set.restrictedLowerCylinder h C,
      p.1 = q.1 → q.2 ≤ p.2 := by
  rintro ⟨x, s⟩ hp ⟨y, t⟩ hq rfl
  rw [cylinder_eq α hxBarC hα_lower hxBar] at hq
  exact EReal.coe_le_coe_iff.mp
    ((EReal.coe_le_coe hq.2).trans ((hα_lower x hq.1).trans (mem_epigraph_univ_iff.mp hp)))

/-- An epigraph point and a point in the restricted lower cylinder bound the
height gap from above at their horizontal displacement. -/
theorem heightGap_le_of_pair
    {n : ℕ} (α : ℝ) {h : (Fin n → ℝ) → EReal} {C : Set (Fin n → ℝ)}
    {p q : (Fin n → ℝ) × ℝ} {z : Fin n → ℝ}
    (hp : p ∈ epigraph (S := (Set.univ : Set (Fin n → ℝ))) h)
    (hq : q ∈ Set.restrictedLowerCylinder h C)
    (hz : p.1 - q.1 = z) :
    Set.heightGap (epigraph Set.univ h) (Set.restrictedLowerCylinder h C) z ≤ ((p.2 - q.2 : ℝ) : EReal) := by
  exact Set.heightGap_le_of_pair hp hq hz

/-- At a finite attained restricted minimum, the contact pair realizes zero
height gap and every pair at zero displacement has nonnegative height difference. -/
theorem heightGap_zero_eq_zero
    {n : ℕ} (h : (Fin n → ℝ) → EReal) (C : Set (Fin n → ℝ))
    (α : ℝ) {xBar : Fin n → ℝ} (hxBarC : xBar ∈ C)
    (hα_lower : ∀ x ∈ C, (α : EReal) ≤ h x) (hxBar : h xBar = (α : EReal)) :
    Set.heightGap (epigraph Set.univ h) (Set.restrictedLowerCylinder h C) 0 = 0 := by
  exact Set.heightGap_zero_eq_zero (contact_mem_epigraph α hxBar)
    (contact_mem_cylinder α hxBarC hα_lower hxBar) (fiber_height_order α hxBarC hα_lower hxBar)

/-- For a proper convex objective with an attained finite restricted minimum,
the height gap is the infimum of the translated objective difference over the translated
feasible set shifted by the prescribed displacement. -/
theorem heightGap_eq_translated_sInf
    {n : ℕ} {h : (Fin n → ℝ) → EReal} {C : Set (Fin n → ℝ)}
    (α : ℝ) {xBar : Fin n → ℝ}
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) h)
    (hxBarC : xBar ∈ C)
    (hα_lower : ∀ x ∈ C, (α : EReal) ≤ h x)
    (hxBar : h xBar = (α : EReal))
    (z : Fin n → ℝ) :
    Set.heightGap (epigraph Set.univ h) (Set.restrictedLowerCylinder h C) z =
      sInf {r : EReal |
        ∃ y : Fin n → ℝ,
          y ∈ Set.image
              (fun u : Fin n → ℝ => u + z)
              ((fun u ↦ xBar + u) ⁻¹' C) ∧
            r = translatedDifferenceFunctionAt h xBar y} := by
  let D : Set (Fin n → ℝ) := (fun u ↦ xBar + u) ⁻¹' C
  let S : Set EReal :=
    {r : EReal |
      ∃ y : Fin n → ℝ, y ∈ Set.image (fun u : Fin n → ℝ => u + z) D ∧
        r = translatedDifferenceFunctionAt h xBar y}
  apply le_antisymm
  · -- Every translated witness gives one admissible epigraph/auxiliary pair on the `z`-slice.
    refine le_sInf ?_
    intro r hr
    rcases hr with ⟨y, hyImage, rfl⟩
    rcases hyImage with ⟨u, huD, rfl⟩
    have huC : xBar + u ∈ C := by
      simpa [D] using huD
    have hAuxEq :
        Set.restrictedLowerCylinder h C = C ×ˢ Set.Iic α :=
      cylinder_eq
        (h := h) (C := C) α hxBarC hα_lower hxBar
    have hqAux : (xBar + u, α) ∈ Set.restrictedLowerCylinder h C := by
      rw [hAuxEq]
      exact ⟨huC, Set.mem_Iic.mpr le_rfl⟩
    by_cases htop : h (xBar + (u + z)) = (⊤ : EReal)
    · -- If the translated-difference value is `⊤`, the infimum bound is automatic.
      have htopGap :
          translatedDifferenceFunctionAt h xBar (u + z) = (⊤ : EReal) := by
        rw [translatedDifferenceFunctionAt, htop, hxBar]
        simp
      simpa [htopGap]
    · -- Otherwise choose the real epigraph height `μ = h (xBar + (u + z)).toReal`.
      let μ : ℝ := (h (xBar + (u + z))).toReal
      have hμ : h (xBar + (u + z)) = (μ : EReal) := by
        have hnotbot : h (xBar + (u + z)) ≠ (⊥ : EReal) :=
          hproper.2.2 (xBar + (u + z)) (by simp)
        simpa [μ] using (EReal.coe_toReal (x := h (xBar + (u + z))) htop hnotbot).symm
      have hpEpi : (xBar + (u + z), μ) ∈ epigraph (S := (Set.univ : Set (Fin n → ℝ))) h := by
        rw [mem_epigraph_univ_iff]
        simpa [hμ]
      have hzPair : (xBar + (u + z)) - (xBar + u) = z := by
        simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
      have hGap :
          Set.heightGap (epigraph Set.univ h) (Set.restrictedLowerCylinder h C) z ≤ ((μ - α : ℝ) : EReal) := by
        simpa using
          heightGap_le_of_pair
            (α := α) (h := h) (C := C)
            (p := (xBar + (u + z), μ)) (q := (xBar + u, α))
            hpEpi hqAux hzPair
      have hTranslate :
          translatedDifferenceFunctionAt h xBar (u + z) = ((μ - α : ℝ) : EReal) := by
        rw [translatedDifferenceFunctionAt, hxBar, hμ]
        simp [EReal.coe_sub]
      exact hGap.trans_eq hTranslate.symm
  · -- Each admissible pair controls the translated infimum from above.
    rw [Set.heightGap]
    refine le_iInf ?_
    intro p
    refine le_iInf ?_
    intro q
    by_cases hzPair : p.1.1 - q.1.1 = z
    · have hAuxEq :
          Set.restrictedLowerCylinder h C = C ×ˢ Set.Iic α :=
        cylinder_eq
          (h := h) (C := C) α hxBarC hα_lower hxBar
      have hqText : q.1 ∈ C ×ˢ Set.Iic α := by
        simpa [hAuxEq] using q.2
      have hqC : q.1.1 ∈ C := hqText.1
      have hqLeAlpha : q.1.2 ≤ α := hqText.2
      have hpLe : h p.1.1 ≤ (p.1.2 : EReal) := (mem_epigraph_univ_iff (f := h)).1 p.2
      have hp_ne_top : h p.1.1 ≠ (⊤ : EReal) := by
        intro hp_top
        have : (⊤ : EReal) ≤ (p.1.2 : EReal) := by simpa [hp_top] using hpLe
        exact EReal.coe_ne_top p.1.2 (top_unique this)
      have hp_ne_bot : h p.1.1 ≠ (⊥ : EReal) := hproper.2.2 p.1.1 (by simp)
      let μp : ℝ := (h p.1.1).toReal
      have hμp : h p.1.1 = (μp : EReal) := by
        simpa [μp] using (EReal.coe_toReal (x := h p.1.1) hp_ne_top hp_ne_bot).symm
      have hpRealLe : μp ≤ p.1.2 := by
        have : ((μp : ℝ) : EReal) ≤ (p.1.2 : EReal) := by simpa [hμp] using hpLe
        exact_mod_cast this
      have hGapReal : μp - α ≤ p.1.2 - q.1.2 := by
        linarith
      have huD : q.1.1 - xBar ∈ D := by
        change xBar + (q.1.1 - xBar) ∈ C
        simpa [add_comm xBar] using hqC
      have hImage :
          p.1.1 - xBar ∈ Set.image (fun u : Fin n → ℝ => u + z) D := by
        refine ⟨q.1.1 - xBar, huD, ?_⟩
        have : q.1.1 - xBar + z = p.1.1 - xBar := by
          calc
            q.1.1 - xBar + z = q.1.1 - xBar + (p.1.1 - q.1.1) := by rw [hzPair]
            _ = p.1.1 - xBar := by
                  simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
        simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
      have hTranslateLe :
          translatedDifferenceFunctionAt h xBar (p.1.1 - xBar) ≤
            ((p.1.2 - q.1.2 : ℝ) : EReal) := by
        have hcancel : xBar + (p.1.1 - xBar) = p.1.1 := by
          simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
        rw [translatedDifferenceFunctionAt, hcancel, hxBar, hμp]
        have : ((μp - α : ℝ) : EReal) ≤ ((p.1.2 - q.1.2 : ℝ) : EReal) := by
          exact_mod_cast hGapReal
        simpa [EReal.coe_sub] using this
      have hInfLe :
          sInf S ≤ translatedDifferenceFunctionAt h xBar (p.1.1 - xBar) := by
        refine sInf_le ?_
        exact ⟨p.1.1 - xBar, hImage, rfl⟩
      exact le_trans hInfLe (by simpa [S, hzPair] using hTranslateLe)
    · -- Off the exact slice, the branch contributes `⊤`, so the infimum bound is immediate.
      simp [hzPair]

/-- Every nonnegative vertical height at zero balance is in the raw separator
cone, by adding the raised epigraph contact and the negated lower contact. -/
theorem vertical_mem_separatorHull
    {n : ℕ} (h : (Fin n → ℝ) → EReal) (C : Set (Fin n → ℝ))
    (α : ℝ) {xBar : Fin n → ℝ} (hxBarC : xBar ∈ C)
    (hα_lower : ∀ x ∈ C, (α : EReal) ≤ h x) (hxBar : h xBar = (α : EReal))
    {δ : ℝ} (hδ : 0 ≤ δ) :
    packedVertical (n := n) δ ∈
      ConvexCone.hull ℝ
        (separatorGenerators h C) := by
  have hp : (xBar, α + δ) ∈ epigraph Set.univ h := by
    apply mem_epigraph_univ_iff.mpr
    rw [hxBar]
    exact EReal.coe_le_coe (le_add_of_nonneg_right hδ)
  have hq := contact_mem_cylinder α hxBarC hα_lower hxBar
  have hd : (xBar, α + δ) - (xBar, α) = (0, δ) := by
    ext <;> simp
  rw [packedVertical, separatorGenerators]
  simpa only [hd] using
    ConvexCone.mem_signedHull_of_commonPoint (e := packing n) hp hq

/-- A zero-balance point in the raw separator cone splits into epigraph and
lower-cylinder combinations on a common finite index set, with nonnegative weights and
equal total mass. -/
theorem split_separatorHull_zero
    {n : ℕ} (h : (Fin n → ℝ) → EReal) (C : Set (Fin n → ℝ))
    (α : ℝ) {xBar : Fin n → ℝ} (hxBarC : xBar ∈ C)
    (hα_lower : ∀ x ∈ C, (α : EReal) ≤ h x) (hxBar : h xBar = (α : EReal))
    {z : Fin n → ℝ} {δ : ℝ}
    (hMem :
      packing n ((z, δ), 0) ∈
        ConvexCone.hull ℝ
          (separatorGenerators h C)) :
    ∃ m : ℕ, ∃ p q : Fin m → (Fin n → ℝ) × ℝ, ∃ lam mu : Fin m → ℝ,
      (∀ i, p i ∈ epigraph (S := (Set.univ : Set (Fin n → ℝ))) h) ∧
      (∀ i, q i ∈ Set.restrictedLowerCylinder h C) ∧
      (∀ i, 0 ≤ lam i) ∧ (∀ i, 0 ≤ mu i) ∧
      z = ∑ i, lam i • (p i).1 - ∑ i, mu i • (q i).1 ∧
      δ = ∑ i, lam i * (p i).2 - ∑ i, mu i * (q i).2 ∧
      ∑ i, lam i = ∑ i, mu i := by
  obtain ⟨m, p, q, lam, mu, hp, hq, hlam, hmu, hvec, hmass⟩ :=
    ConvexCone.split_signedHull_zero
      ⟨(xBar, α), contact_mem_epigraph α hxBar⟩
      ⟨(xBar, α), contact_mem_cylinder α hxBarC hα_lower hxBar⟩
      (e := packing n) (z := (z, δ)) hMem
  exact ⟨m, p, q, lam, mu, hp, hq, hlam, hmu,
    by simpa [Prod.fst_sum] using congrArg Prod.fst hvec,
    by simpa [Prod.snd_sum, smul_eq_mul] using congrArg Prod.snd hvec, hmass⟩

/-- A zero-balance point in the raw separator cone is the difference of an
epigraph point and a lower-cylinder point scaled by a common nonnegative mass. -/
theorem exists_commonMass_of_mem_separatorHull
    {n : ℕ} (h : (Fin n → ℝ) → EReal) (C : Set (Fin n → ℝ))
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) h)
    (hCconvex : Convex ℝ C)
    (α : ℝ) {xBar : Fin n → ℝ} (hxBarC : xBar ∈ C)
    (hα_lower : ∀ x ∈ C, (α : EReal) ≤ h x) (hxBar : h xBar = (α : EReal))
    {z : Fin n → ℝ} {δ : ℝ}
    (hMem :
      packing n ((z, δ), 0) ∈
        ConvexCone.hull ℝ
          (separatorGenerators h C)) :
    ∃ τ : ℝ, 0 ≤ τ ∧
      ∃ p : (Fin n → ℝ) × ℝ, p ∈ epigraph (S := (Set.univ : Set (Fin n → ℝ))) h ∧
      ∃ q : (Fin n → ℝ) × ℝ, q ∈ Set.restrictedLowerCylinder h C ∧
        z = τ • (p.1 - q.1) ∧ δ = τ * (p.2 - q.2) := by
  have hConv : Convex ℝ (Set.restrictedLowerCylinder h C) := by
    rw [cylinder_eq α hxBarC hα_lower hxBar]
    exact hCconvex.prod (convex_Iic α)
  obtain ⟨τ, hτ, p, hp, q, hq, hvec⟩ :=
    ConvexCone.exists_smul_sub_of_mem_signedHull_zero
      ⟨(xBar, α), contact_mem_epigraph α hxBar⟩
      ⟨(xBar, α), contact_mem_cylinder α hxBarC hα_lower hxBar⟩
      (convex_epigraph_of_convexFunctionOn hproper.1) hConv
      (e := packing n) (z := (z, δ)) hMem
  exact ⟨τ, hτ, p, hp, q, hq, congrArg Prod.fst hvec, congrArg Prod.snd hvec⟩

/-- Under the constrained minimum hypotheses, pure vertical points at zero
balance in the raw separator cone have nonnegative height. -/
theorem vertical_nonneg_of_mem_separatorHull
    {n : ℕ} (h : (Fin n → ℝ) → EReal) (C : Set (Fin n → ℝ))
    (hclosed : ERealFunction.ClosedConvexFunction h)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) h)
    (hCne : Set.Nonempty C) (hCclosed : IsClosed C) (hCconvex : Convex ℝ C)
    (α : ℝ) {xBar : Fin n → ℝ} (hxBarC : xBar ∈ C)
    (hα_lower : ∀ x ∈ C, (α : EReal) ≤ h x) (hxBar : h xBar = (α : EReal)) :
    ∀ {δ : ℝ},
      packedVertical (n := n) δ ∈
          ConvexCone.hull ℝ
            (separatorGenerators h C) →
        0 ≤ δ := by
  intro δ hMem
  have hConv : Convex ℝ (Set.restrictedLowerCylinder h C) := by
    rw [cylinder_eq α hxBarC hα_lower hxBar]
    exact hCconvex.prod (convex_Iic α)
  exact ConvexCone.vertical_nonneg_of_mem_signedHull
    ⟨(xBar, α), contact_mem_epigraph α hxBar⟩
    ⟨(xBar, α), contact_mem_cylinder α hxBarC hα_lower hxBar⟩
    (convex_epigraph_of_convexFunctionOn hproper.1) hConv
    (fiber_height_order α hxBarC hα_lower hxBar) (e := packing n) hMem

/-- Under the constrained minimum hypotheses, the raw separator cone excludes
the packed negative vertical direction at zero balance. -/
theorem negativeVertical_not_mem_separatorHull
    {n : ℕ} (h : (Fin n → ℝ) → EReal) (C : Set (Fin n → ℝ))
    (hclosed : ERealFunction.ClosedConvexFunction h)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) h)
    (hCne : Set.Nonempty C) (hCclosed : IsClosed C) (hCconvex : Convex ℝ C)
    (α : ℝ) {xBar : Fin n → ℝ} (hxBarC : xBar ∈ C)
    (hα_lower : ∀ x ∈ C, (α : EReal) ≤ h x) (hxBar : h xBar = (α : EReal)) :
    packedVertical (n := n) (-1) ∉
      (ConvexCone.hull ℝ
        (separatorGenerators h C) :
          Set (Fin (n + 2) → ℝ)) := by
  intro hMem
  have hn : 0 ≤ (-1 : ℝ) :=
    vertical_nonneg_of_mem_separatorHull h C hclosed hproper hCne hCclosed hCconvex
      α hxBarC hα_lower hxBar hMem
  linarith

/-- Decode a packed separating normal into affine coefficients on the
epigraph and auxiliary generators, while recording the forbidden-vector dot product as `-t`. -/
theorem decodePackedSeparator
    {n : ℕ} {h : (Fin n → ℝ) → EReal} {C : Set (Fin n → ℝ)}
    {w : Fin (n + 2) → ℝ}
    (hHalfspace :
      (ConvexCone.hull ℝ
          (separatorGenerators h C) :
            Set (Fin (n + 2) → ℝ)) ⊆
        {z : Fin (n + 2) → ℝ | dotProduct z w ≤ 0}) :
    ∃ a : ℝ, ∃ b : Fin n → ℝ, ∃ t : ℝ,
      (∀ p ∈ epigraph (S := (Set.univ : Set (Fin n → ℝ))) h,
        a + p.1 ⬝ᵥ b + t * p.2 ≤ 0) ∧
      (∀ q ∈ Set.restrictedLowerCylinder h C,
        0 ≤ a + q.1 ⬝ᵥ b + t * q.2) ∧
      dotProduct (packedVertical (n := n) (-1)) w = -t := by
  let q : (Fin (n + 1) → ℝ) × ℝ := (prodLinearEquiv_append_coord (n := n + 1)).symm w
  let p : (Fin n → ℝ) × ℝ := (prodLinearEquiv_append_coord (n := n)).symm q.1
  have hdotPacked :
      ∀ (lam : ℝ) (x : Fin n → ℝ) (μ : ℝ),
        dotProduct
            (prodLinearEquiv_append_coord (n := n + 1)
              (prodLinearEquiv_append_coord (n := n) (x, μ), lam))
            w =
          x ⬝ᵥ p.1 + μ * p.2 + lam * q.2 := by
    intro lam x μ
    -- Unpack the two appended coordinates one layer at a time.
    calc
      dotProduct
          (prodLinearEquiv_append_coord (n := n + 1)
            (prodLinearEquiv_append_coord (n := n) (x, μ), lam))
          w
          =
        dotProduct
            (prodLinearEquiv_append_coord (n := n + 1)
              (prodLinearEquiv_append_coord (n := n) (x, μ), lam))
            (prodLinearEquiv_append_coord (n := n + 1) q) := by
              simp [q]
      _ =
        dotProduct (prodLinearEquiv_append_coord (n := n) (x, μ)) q.1 + lam * q.2 := by
          simpa [q] using
            dotProduct_prodLinearEquiv_append_coord
              (n := n + 1)
              (p := (prodLinearEquiv_append_coord (n := n) (x, μ), lam))
              (q := q)
      _ = x ⬝ᵥ p.1 + μ * p.2 + lam * q.2 := by
          have hInner :
              dotProduct (prodLinearEquiv_append_coord (n := n) (x, μ)) q.1 =
                x ⬝ᵥ p.1 + μ * p.2 := by
            calc
              dotProduct (prodLinearEquiv_append_coord (n := n) (x, μ)) q.1
                  =
                dotProduct (prodLinearEquiv_append_coord (n := n) (x, μ))
                  (prodLinearEquiv_append_coord (n := n) p) := by
                    simp [p]
              _ = x ⬝ᵥ p.1 + μ * p.2 := by
                  simpa [p] using
                    dotProduct_prodLinearEquiv_append_coord
                      (n := n) (p := (x, μ)) (q := p)
          rw [hInner]
  refine ⟨q.2, p.1, p.2, ?_, ?_, ?_⟩
  · intro r hr
    -- Upper generators already lie in the raw cone hull, so the half-space inequality applies.
    have hy :
        prodLinearEquiv_append_coord (n := n + 1)
            (prodLinearEquiv_append_coord (n := n) (r.1, r.2), (1 : ℝ)) ∈
          separatorGenerators h C :=
      ConvexCone.mem_signedGenerators.mpr (Or.inl ⟨r, hr, (packing_apply r.1 r.2 1).symm⟩)
    have hyHull :
        prodLinearEquiv_append_coord (n := n + 1)
            (prodLinearEquiv_append_coord (n := n) (r.1, r.2), (1 : ℝ)) ∈
          (ConvexCone.hull ℝ
            (separatorGenerators h C) :
              Set (Fin (n + 2) → ℝ)) := by
      exact ConvexCone.subset_hull (R := ℝ) (s := _) hy
    have hyLe :
        dotProduct
            (prodLinearEquiv_append_coord (n := n + 1)
              (prodLinearEquiv_append_coord (n := n) (r.1, r.2), (1 : ℝ)))
            w ≤ 0 :=
      hHalfspace hyHull
    -- Evaluate the packed dot product on the upper branch.
    rw [hdotPacked (1 : ℝ) r.1 r.2, one_mul] at hyLe
    change q.2 + r.1 ⬝ᵥ p.1 + p.2 * r.2 ≤ 0
    linarith [hyLe]
  · intro r hr
    -- Lower generators contribute the negated affine expression.
    have hy :
        prodLinearEquiv_append_coord (n := n + 1)
            (prodLinearEquiv_append_coord (n := n) (-r.1, -r.2), (-1 : ℝ)) ∈
          separatorGenerators h C :=
      ConvexCone.mem_signedGenerators.mpr (Or.inr ⟨r, hr, (packing_apply (-r.1) (-r.2) (-1)).symm⟩)
    have hyHull :
        prodLinearEquiv_append_coord (n := n + 1)
            (prodLinearEquiv_append_coord (n := n) (-r.1, -r.2), (-1 : ℝ)) ∈
          (ConvexCone.hull ℝ
            (separatorGenerators h C) :
              Set (Fin (n + 2) → ℝ)) := by
      exact ConvexCone.subset_hull (R := ℝ) (s := _) hy
    have hyLe :
        dotProduct
            (prodLinearEquiv_append_coord (n := n + 1)
              (prodLinearEquiv_append_coord (n := n) (-r.1, -r.2), (-1 : ℝ)))
            w ≤ 0 :=
      hHalfspace hyHull
    -- The lower packed generator flips all affine coefficients at once.
    rw [hdotPacked (-1 : ℝ) (-r.1) (-r.2)] at hyLe
    rw [neg_dotProduct, neg_one_mul, mul_comm (-r.2) p.2] at hyLe
    linarith
  · -- The forbidden packed vector is exactly the pure negative vertical direction.
    rw [packedVertical, packing_apply]
    rw [hdotPacked (0 : ℝ) (0 : Fin n → ℝ) (-1 : ℝ)]
    simp

/-- Once a packed separator with strictly negative vertical
coefficient is available, its inequalities already imply the desired linear lower bound on the
zero-balance slice gap. -/
theorem heightGap_support_of_packedSeparator
    {n : ℕ} {h : (Fin n → ℝ) → EReal} {C : Set (Fin n → ℝ)}
    {a : ℝ} {b : Fin n → ℝ} {t : ℝ} (htneg : t < 0)
    (hUpper : ∀ p ∈ epigraph (S := (Set.univ : Set (Fin n → ℝ))) h,
      a + p.1 ⬝ᵥ b + t * p.2 ≤ 0)
    (hLower : ∀ q ∈ Set.restrictedLowerCylinder h C,
      0 ≤ a + q.1 ⬝ᵥ b + t * q.2) :
    ∃ xStar : Fin n → ℝ,
      ∀ z : Fin n → ℝ,
        ((z ⬝ᵥ xStar : ℝ) : EReal) ≤ (Set.heightGap (epigraph Set.univ h) (Set.restrictedLowerCylinder h C)) z := by
  let xStar : Fin n → ℝ := ((-t)⁻¹) • b
  refine ⟨xStar, ?_⟩
  intro z
  -- Compare every admissible epigraph/auxiliary pair against the strict packed separator.
  unfold Set.heightGap
  refine le_iInf ?_
  intro p
  refine le_iInf ?_
  intro q
  by_cases hzPair : p.1.1 - q.1.1 = z
  · have hgap :
        (p.1.1 - q.1.1) ⬝ᵥ b ≤ (-t) * (p.1.2 - q.1.2) := by
      have hpLe : a + p.1.1 ⬝ᵥ b + t * p.1.2 ≤ 0 := hUpper p.1 p.2
      have hqGe : 0 ≤ a + q.1.1 ⬝ᵥ b + t * q.1.2 := hLower q.1 q.2
      have hdiff :
          p.1.1 ⬝ᵥ b - q.1.1 ⬝ᵥ b ≤ (-t) * (p.1.2 - q.1.2) := by
        linarith
      simpa [sub_dotProduct] using hdiff
    have htpos : 0 < -t := by linarith
    have hreal :
        z ⬝ᵥ xStar ≤ p.1.2 - q.1.2 := by
      have hdiv :
          ((p.1.1 - q.1.1) ⬝ᵥ b) / (-t) ≤ p.1.2 - q.1.2 := by
        have : ((p.1.1 - q.1.1) ⬝ᵥ b) ≤ (p.1.2 - q.1.2) * (-t) := by
          simpa [mul_comm] using hgap
        exact (_root_.div_le_iff₀ htpos).2 this
      calc
        z ⬝ᵥ xStar = ((p.1.1 - q.1.1) ⬝ᵥ b) / (-t) := by
          simp [xStar, hzPair, dotProduct_smul, smul_eq_mul, div_eq_mul_inv,
            mul_comm, mul_left_comm, mul_assoc]
        _ ≤ p.1.2 - q.1.2 := hdiv
    have hereal :
        ((z ⬝ᵥ xStar : ℝ) : EReal) ≤ (((p.1.2 - q.1.2 : ℝ) : EReal)) :=
      (EReal.coe_le_coe_iff).2 hreal
    simpa [hzPair] using hereal
  · simp [hzPair]

/-- The attained minimizing contact point `xBar` is a constrained
relative minimizer of `h` on `C`. -/
private theorem relativeMinimizerOn_of_contact
    {n : ℕ} {h : (Fin n → ℝ) → EReal} {C : Set (Fin n → ℝ)}
    (α : ℝ) {xBar : Fin n → ℝ} (hxBarC : xBar ∈ C)
    (hα_lower : ∀ x ∈ C, (α : EReal) ≤ h x) (hxBar : h xBar = (α : EReal)) :
    IsRelativeMinimizerOn h C xBar := by
  refine ⟨hxBarC, ?_⟩
  -- Rewrite the restricted infimum using the attained minimizing value `α`.
  calc
    h xBar = (α : EReal) := hxBar
    _ = ⨅ y : C, h y := by
          symm
          exact
            restrictedInf_eq
              (h := h) (C := C) α hxBarC hα_lower hxBar

/-- The qualification hypothesis at the attained constrained minimum
produces a subgradient/normal-cone witness, and that witness supports the zero-balance slice gap
at the origin. -/
theorem exists_linearMinorant_heightGap
    {n : ℕ} {h : (Fin n → ℝ) → EReal} {C : Set (Fin n → ℝ)}
    (hclosed : ERealFunction.ClosedConvexFunction h)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) h)
    (hCne : Set.Nonempty C) (hCclosed : IsClosed C) (hCconvex : Convex ℝ C)
    (hri :
      Set.Nonempty
        (euclideanRelativeInterior_fin n
            (effectiveDomain (Set.univ : Set (Fin n → ℝ)) h) ∩
          euclideanRelativeInterior_fin n C))
    (α : ℝ) {xBar : Fin n → ℝ} (hxBarC : xBar ∈ C)
    (hα_lower : ∀ x ∈ C, (α : EReal) ≤ h x) (hxBar : h xBar = (α : EReal)) :
    ∃ xStar : Fin n → ℝ,
      ∀ z : Fin n → ℝ,
        ((z ⬝ᵥ xStar : ℝ) : EReal) ≤ (Set.heightGap (epigraph Set.univ h) (Set.restrictedLowerCylinder h C)) z := by
  let _ := hclosed
  let _ := hCclosed
  have hmin : IsRelativeMinimizerOn h C xBar :=
    relativeMinimizerOn_of_contact
      (h := h) (C := C) α hxBarC hα_lower hxBar
  have hqual : HasRelativeMinimizerSubgradientQualification h C := Or.inl hri
  have hiff :=
    (_root_.relativeMinimizerOn_subgradient_normalCone
      h C xBar hproper hCne hCconvex).2 hqual
  rcases hiff.mp hmin with ⟨xStarDual, hxSub, hxNormal⟩
  rcases (mem_normal_cone_iff.1 hxNormal) with ⟨_hxBarC', hxNormalIneq⟩
  let xStar : Fin n → ℝ := (dotProductEquiv ℝ (Fin n)).symm xStarDual
  refine ⟨xStar, ?_⟩
  intro z
  -- Compare the subgradient inequality at `p.1` with the normal-cone inequality at `q.1`.
  have hxStarDual_apply :
      ∀ y : Fin n → ℝ, xStarDual y = xStar ⬝ᵥ y := by
    intro y
    simpa [xStar] using (dotProductEquiv_apply_apply ℝ (Fin n) xStar y)
  unfold Set.heightGap
  refine le_iInf ?_
  intro p
  refine le_iInf ?_
  intro q
  by_cases hzPair : p.1.1 - q.1.1 = z
  · have hAuxEq :
        Set.restrictedLowerCylinder h C =
          C ×ˢ Set.Iic α :=
      cylinder_eq
        (h := h) (C := C) α hxBarC hα_lower hxBar
    have hqText : q.1 ∈ C ×ˢ Set.Iic α := by
      simpa [hAuxEq] using q.2
    have hqC : q.1.1 ∈ C := hqText.1
    have hqLeAlpha : q.1.2 ≤ α := hqText.2
    have hpSub :
        (α : EReal) + ((((p.1.1 ⬝ᵥ xStar - xBar ⬝ᵥ xStar : ℝ) : ℝ) : EReal)) ≤ h p.1.1 := by
      -- Rewrite the dual-space subgradient at `xBar` in Euclidean coordinates.
      have hpSubDual :
          h xBar + ((((xStarDual (p.1.1 - xBar) : ℝ) : EReal))) ≤ h p.1.1 :=
        hxSub p.1.1
      have hpSubVec :
          h xBar + ((((p.1.1 - xBar) ⬝ᵥ xStar : ℝ) : EReal)) ≤ h p.1.1 := by
        simpa [hxStarDual_apply, dotProduct_comm] using hpSubDual
      rw [hxBar] at hpSubVec
      simpa [sub_dotProduct] using hpSubVec
    have hpEpi : h p.1.1 ≤ (p.1.2 : EReal) :=
      (mem_epigraph_univ_iff (f := h)).1 p.2
    have hpReal : α + (p.1.1 ⬝ᵥ xStar - xBar ⬝ᵥ xStar) ≤ p.1.2 := by
      exact_mod_cast le_trans hpSub hpEpi
    have hqNormalReal : xBar ⬝ᵥ xStar ≤ q.1.1 ⬝ᵥ xStar := by
      -- The auxiliary point lies in `C`, so the normal-cone inequality controls its translate.
      have hqNormalDual : (-xStarDual) (q.1.1 - xBar) ≤ 0 := hxNormalIneq q.1.1 hqC
      have hqNormalDualEval : -(xStarDual (q.1.1 - xBar)) ≤ 0 := by
        simpa using hqNormalDual
      have hqNormalDual' : 0 ≤ xStarDual (q.1.1 - xBar) := by
        have := hqNormalDualEval
        linarith
      have hqNormalVec : 0 ≤ (q.1.1 - xBar) ⬝ᵥ xStar := by
        simpa [hxStarDual_apply, dotProduct_comm] using hqNormalDual'
      have hqNormalVec' : 0 ≤ q.1.1 ⬝ᵥ xStar - xBar ⬝ᵥ xStar := by
        simpa [sub_dotProduct] using hqNormalVec
      linarith
    have hReal : z ⬝ᵥ xStar ≤ p.1.2 - q.1.2 := by
      have hzRewrite : z ⬝ᵥ xStar = p.1.1 ⬝ᵥ xStar - q.1.1 ⬝ᵥ xStar := by
        calc
          z ⬝ᵥ xStar = (p.1.1 - q.1.1) ⬝ᵥ xStar := by rw [← hzPair]
          _ = p.1.1 ⬝ᵥ xStar - q.1.1 ⬝ᵥ xStar := by
                simp [sub_dotProduct]
      rw [hzRewrite]
      linarith
    have hCast :
        ((z ⬝ᵥ xStar : ℝ) : EReal) ≤ (((p.1.2 - q.1.2 : ℝ) : EReal)) := by
      exact_mod_cast hReal
    simpa [hzPair] using hCast
  · simp [hzPair]

/-- A linear lower bound on the zero-balance slice gap decodes
directly into the textbook separating hyperplane. -/
theorem exists_separator_of_heightGap_support
    {n : ℕ} {h : (Fin n → ℝ) → EReal} {C : Set (Fin n → ℝ)}
    (α : ℝ) {xBar : Fin n → ℝ} (hxBarC : xBar ∈ C)
    (hα_lower : ∀ x ∈ C, (α : EReal) ≤ h x) (hxBar : h xBar = (α : EReal))
    {xStar : Fin n → ℝ}
    (hSupport :
      ∀ z : Fin n → ℝ,
        ((z ⬝ᵥ xStar : ℝ) : EReal) ≤ (Set.heightGap (epigraph Set.univ h) (Set.restrictedLowerCylinder h C)) z) :
    ∃ β : ℝ,
      (∀ p ∈ epigraph (S := (Set.univ : Set (Fin n → ℝ))) h,
        p.1 ⬝ᵥ xStar + β ≤ p.2) ∧
      ∀ q ∈ Set.restrictedLowerCylinder h C,
        q.2 ≤ q.1 ⬝ᵥ xStar + β := by
  let β : ℝ := α - xBar ⬝ᵥ xStar
  have hContactEpi :
      (xBar, α) ∈ epigraph (S := (Set.univ : Set (Fin n → ℝ))) h :=
    contact_mem_epigraph (h := h) α hxBar
  have hContactAux :
      (xBar, α) ∈ Set.restrictedLowerCylinder h C :=
    contact_mem_cylinder
      (h := h) (C := C) α hxBarC hα_lower hxBar
  refine ⟨β, ?_, ?_⟩
  · intro p hp
    -- Compare the support inequality with the contact auxiliary point `(xBar, α)`.
    have hGapLe :
        (Set.heightGap (epigraph Set.univ h) (Set.restrictedLowerCylinder h C)) (p.1 - xBar) ≤
          ((p.2 - α : ℝ) : EReal) := by
      exact ConstrainedMinimum.heightGap_le_of_pair
          (α := α) (h := h) (C := C) (p := p) (q := (xBar, α))
          hp hContactAux (by simp)
    have hReal :
        (p.1 - xBar) ⬝ᵥ xStar ≤ p.2 - α := by
      exact_mod_cast le_trans (hSupport (p.1 - xBar)) hGapLe
    have hDiff :
        p.1 ⬝ᵥ xStar - xBar ⬝ᵥ xStar ≤ p.2 - α := by
      simpa [sub_dotProduct] using hReal
    dsimp [β]
    linarith
  · intro q hq
    -- Compare the same support inequality with the contact epigraph point `(xBar, α)`.
    have hGapLe :
        (Set.heightGap (epigraph Set.univ h) (Set.restrictedLowerCylinder h C)) (xBar - q.1) ≤
          ((α - q.2 : ℝ) : EReal) := by
      exact ConstrainedMinimum.heightGap_le_of_pair
          (α := α) (h := h) (C := C) (p := (xBar, α)) (q := q)
          hContactEpi hq (by simp)
    have hReal :
        (xBar - q.1) ⬝ᵥ xStar ≤ α - q.2 := by
      exact_mod_cast le_trans (hSupport (xBar - q.1)) hGapLe
    have hDiff :
        xBar ⬝ᵥ xStar - q.1 ⬝ᵥ xStar ≤ α - q.2 := by
      simpa [sub_dotProduct] using hReal
    dsimp [β]
    linarith

/-- Once the perturbation function admits a supporting linear
minorant, the separator can be encoded in the packed affine-coefficient format with `t = -1`. -/
theorem exists_packedAffineSeparator
    {n : ℕ} {h : (Fin n → ℝ) → EReal} {C : Set (Fin n → ℝ)}
    (hclosed : ERealFunction.ClosedConvexFunction h)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) h)
    (hCne : Set.Nonempty C) (hCclosed : IsClosed C) (hCconvex : Convex ℝ C)
    (hri :
      Set.Nonempty
        (euclideanRelativeInterior_fin n
            (effectiveDomain (Set.univ : Set (Fin n → ℝ)) h) ∩
          euclideanRelativeInterior_fin n C))
    (α : ℝ) {xBar : Fin n → ℝ} (hxBarC : xBar ∈ C)
    (hα_lower : ∀ x ∈ C, (α : EReal) ≤ h x) (hxBar : h xBar = (α : EReal)) :
    ∃ a : ℝ, ∃ b : Fin n → ℝ, ∃ t : ℝ,
      t < 0 ∧
        (∀ p ∈ epigraph (S := (Set.univ : Set (Fin n → ℝ))) h,
          a + p.1 ⬝ᵥ b + t * p.2 ≤ 0) ∧
        (∀ q ∈ Set.restrictedLowerCylinder h C,
          0 ≤ a + q.1 ⬝ᵥ b + t * q.2) := by
  -- Encode the supporting linear minorant of the perturbation function with the fixed choice `t = -1`.
  obtain ⟨xStar, hSupport⟩ :=
    exists_linearMinorant_heightGap
      (h := h) (C := C) hclosed hproper hCne hCclosed hCconvex hri α hxBarC hα_lower hxBar
  obtain ⟨β, hUpper, hLower⟩ :=
    exists_separator_of_heightGap_support
      (h := h) (C := C) α hxBarC hα_lower hxBar hSupport
  refine ⟨β, xStar, -1, by norm_num, ?_, ?_⟩
  · intro p hp
    -- Rewrite the non-vertical separator inequality into the packed affine form.
    have hpSep : p.1 ⬝ᵥ xStar + β ≤ p.2 := hUpper p hp
    linarith
  · intro q hq
    -- The auxiliary-side separator inequality gives the same packed form with `t = -1`.
    have hqSep : q.2 ≤ q.1 ⬝ᵥ xStar + β := hLower q hq
    linarith

/-- A packed separator with negative vertical coefficient normalizes to
the non-vertical graph inequalities of the theorem. -/
theorem exists_affineSeparator_of_packed
    {n : ℕ} {h : (Fin n → ℝ) → EReal} {C : Set (Fin n → ℝ)}
    {a : ℝ} {b : Fin n → ℝ} {t : ℝ} (ht : t < 0)
    (hUpper : ∀ p ∈ epigraph (S := (Set.univ : Set (Fin n → ℝ))) h,
      a + p.1 ⬝ᵥ b + t * p.2 ≤ 0)
    (hLower : ∀ q ∈ Set.restrictedLowerCylinder h C,
      0 ≤ a + q.1 ⬝ᵥ b + t * q.2) :
    ∃ xStar : Fin n → ℝ, ∃ β : ℝ,
      (∀ p ∈ epigraph (S := (Set.univ : Set (Fin n → ℝ))) h,
        p.1 ⬝ᵥ xStar + β ≤ p.2) ∧
      ∀ q ∈ Set.restrictedLowerCylinder h C,
        q.2 ≤ q.1 ⬝ᵥ xStar + β := by
  refine ⟨(-1 / t : ℝ) • b, -(a / t), ?_⟩
  have hrepr :
      ∀ x : Fin n → ℝ,
        x ⬝ᵥ ((-1 / t : ℝ) • b) + -(a / t) = -(a + x ⬝ᵥ b) / t := by
    intro x
    simp [dotProduct_smul, smul_eq_mul, div_eq_mul_inv]
    ring
  refine ⟨?_, ?_⟩
  · intro p hp
    -- Divide the epigraph inequality by the negative vertical coefficient.
    have hSlice : a + p.1 ⬝ᵥ b + t * p.2 ≤ 0 := hUpper p hp
    have hNumerator : p.2 * t ≤ -(a + p.1 ⬝ᵥ b) := by
      have hSlice' : a + p.1 ⬝ᵥ b + p.2 * t ≤ 0 := by
        simpa [mul_comm, add_assoc, add_left_comm, add_comm] using hSlice
      linarith
    rw [hrepr p.1]
    exact (div_le_iff_of_neg ht).2 hNumerator
  · intro q hq
    -- Divide the auxiliary-set inequality by the same negative coefficient.
    have hSlice : 0 ≤ a + q.1 ⬝ᵥ b + t * q.2 := hLower q hq
    have hNumerator : -(a + q.1 ⬝ᵥ b) ≤ q.2 * t := by
      have hSlice' : 0 ≤ a + q.1 ⬝ᵥ b + q.2 * t := by
        simpa [mul_comm, add_assoc, add_left_comm, add_comm] using hSlice
      linarith
    rw [hrepr q.1]
    exact (le_div_iff_of_neg ht).2 (by simpa [mul_comm] using hNumerator)

/-- At a finite attained constrained minimum, a relative-interior qualification yields
a graph hyperplane that weakly separates the epigraph and restricted lower cylinder
and passes through the minimizing contact point. -/
theorem exists_affineSeparator
    {n : ℕ} (h : (Fin n → ℝ) → EReal) (C : Set (Fin n → ℝ))
    (hclosed : ERealFunction.ClosedConvexFunction h)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) h)
    (hCne : Set.Nonempty C) (hCclosed : IsClosed C) (hCconvex : Convex ℝ C)
    (hri :
      Set.Nonempty
        (euclideanRelativeInterior_fin n
            (effectiveDomain (Set.univ : Set (Fin n → ℝ)) h) ∩
          euclideanRelativeInterior_fin n C))
    (α : ℝ) {xBar : Fin n → ℝ} (hxBarC : xBar ∈ C)
    (hα_lower : ∀ x ∈ C, (α : EReal) ≤ h x) (hxBar : h xBar = (α : EReal)) :
    ∃ xStar : Fin n → ℝ, ∃ β : ℝ,
      (∀ p ∈ epigraph (S := (Set.univ : Set (Fin n → ℝ))) h,
        p.1 ⬝ᵥ xStar + β ≤ p.2) ∧
      (∀ p ∈ Set.restrictedLowerCylinder h C,
        p.2 ≤ p.1 ⬝ᵥ xStar + β) ∧
      α = xBar ⬝ᵥ xStar + β := by
  -- Use the qualification hypothesis `hri` to obtain the supporting minorant
  -- for `Γ = (Set.heightGap (epigraph Set.univ h) (Set.restrictedLowerCylinder h C))`, then decode it into a separator.
  obtain ⟨a, b, t, ht, hUpper, hLower⟩ :=
    exists_packedAffineSeparator
      (h := h) (C := C) hclosed hproper hCne hCclosed hCconvex hri α hxBarC hα_lower hxBar
  -- Normalize the packed half-space coefficients into the graph form `μ = x ⬝ᵥ xStar + β`.
  rcases
    exists_affineSeparator_of_packed
      (h := h) (C := C) ht hUpper hLower with
    ⟨xStar, β, hsep_epi, hsep_aux⟩
  refine ⟨xStar, β, hsep_epi, hsep_aux, ?_⟩
  have hContactEpi :
      (xBar, α) ∈ epigraph (S := (Set.univ : Set (Fin n → ℝ))) h :=
    contact_mem_epigraph (h := h) α hxBar
  have hContactAux :
      (xBar, α) ∈ Set.restrictedLowerCylinder h C :=
    contact_mem_cylinder
      (h := h) (C := C) α hxBarC hα_lower hxBar
  have hEqLe : xBar ⬝ᵥ xStar + β ≤ α := hsep_epi (xBar, α) hContactEpi
  have hEqGe : α ≤ xBar ⬝ᵥ xStar + β := hsep_aux (xBar, α) hContactAux
  exact le_antisymm hEqGe hEqLe

/-- Evaluating the two separator inequalities at the common contact
point `(xBar, α)` forces the separator to pass through that point. -/
theorem contact_eq_of_separator
    {n : ℕ} (h : (Fin n → ℝ) → EReal) (C : Set (Fin n → ℝ))
    (α : ℝ) {xBar : Fin n → ℝ} (hxBarC : xBar ∈ C)
    (hα_lower : ∀ x ∈ C, (α : EReal) ≤ h x) (hxBar : h xBar = (α : EReal))
    (xStar : Fin n → ℝ) (β : ℝ)
    (hsep_epi : ∀ p ∈ epigraph (S := (Set.univ : Set (Fin n → ℝ))) h,
      p.1 ⬝ᵥ xStar + β ≤ p.2)
    (hsep_aux : ∀ p ∈ Set.restrictedLowerCylinder h C,
      p.2 ≤ p.1 ⬝ᵥ xStar + β) :
    α = xBar ⬝ᵥ xStar + β := by
  -- The epigraph separator gives the upper bound at the contact point.
  have hContactEpi :
      (xBar, α) ∈ epigraph (S := (Set.univ : Set (Fin n → ℝ))) h :=
    contact_mem_epigraph (h := h) α hxBar
  -- The auxiliary-set separator gives the matching lower bound at the same point.
  have hContactAux :
      (xBar, α) ∈ Set.restrictedLowerCylinder h C :=
    contact_mem_cylinder
      (h := h) (C := C) α hxBarC hα_lower hxBar
  have hEqLe : xBar ⬝ᵥ xStar + β ≤ α := hsep_epi (xBar, α) hContactEpi
  have hEqGe : α ≤ xBar ⬝ᵥ xStar + β := hsep_aux (xBar, α) hContactAux
  exact le_antisymm hEqGe hEqLe

/-- A finite value of `h` can be rewritten with `toReal`, and the
corresponding point lies on the epigraph with the same ordinate. -/
private theorem finiteValue_toReal_mem_epigraph
    {n : ℕ} (h : (Fin n → ℝ) → EReal) (z : Fin n → ℝ)
    (hzTop : h z ≠ (⊤ : EReal)) (hzBot : h z ≠ (⊥ : EReal)) :
    (z, (h z).toReal) ∈ epigraph (S := (Set.univ : Set (Fin n → ℝ))) h ∧
      h z = (((h z).toReal : ℝ) : EReal) := by
  -- Recover the finite extended-real value from `toReal` before packaging the epigraph point.
  have hzEq : h z = (((h z).toReal : ℝ) : EReal) := by
    simpa using (EReal.coe_toReal (x := h z) hzTop hzBot).symm
  constructor
  · -- The epigraph condition is exactly the inequality obtained from the recovered value.
    exact
      (mem_epigraph_univ_iff (f := h) (x := z) (μ := (h z).toReal)).2
        (EReal.le_coe_toReal hzTop)
  · exact hzEq

/-- The epigraph-side separator inequality rewrites into the
subgradient inequality for `h` at `xBar`. -/
private theorem subgradient_of_epigraphSeparator
    {n : ℕ} (h : (Fin n → ℝ) → EReal)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) h)
    (α : ℝ) {xBar : Fin n → ℝ} (hxBar : h xBar = (α : EReal))
    (xStar : Fin n → ℝ) (β : ℝ)
    (hEq : α = xBar ⬝ᵥ xStar + β)
    (hsep_epi : ∀ p ∈ epigraph (S := (Set.univ : Set (Fin n → ℝ))) h,
      p.1 ⬝ᵥ xStar + β ≤ p.2) :
    dotProductEquiv ℝ (Fin n) xStar ∈ subgradientInequalitySet h xBar := by
  rw [subgradientInequalitySet]
  intro z
  by_cases hzTop : h z = (⊤ : EReal)
  · -- If `h z = ⊤`, the defining subgradient inequality is immediate.
    simp [hzTop]
  · have hzBot : h z ≠ (⊥ : EReal) := hproper.2.2 z (by simp)
    -- Package the finite `EReal` value as an actual epigraph point with real ordinate.
    rcases
      finiteValue_toReal_mem_epigraph
        (h := h) z hzTop hzBot with
      ⟨hzEpi, hzEq⟩
    let μ : ℝ := (h z).toReal
    have hzSep : z ⬝ᵥ xStar + β ≤ μ := hsep_epi (z, μ) hzEpi
    -- Substituting the contact equality turns the separator inequality into the subgradient bound.
    have hReal :
        α + (z - xBar) ⬝ᵥ xStar ≤ μ := by
      calc
        α + (z - xBar) ⬝ᵥ xStar
            = α + (z ⬝ᵥ xStar - xBar ⬝ᵥ xStar) := by
                simp [sub_dotProduct]
        _ = z ⬝ᵥ xStar + β := by
              linarith [hEq]
        _ ≤ μ := hzSep
    have hReal' :
        α + xStar ⬝ᵥ (z - xBar) ≤ μ := by
      simpa [dotProduct_comm] using hReal
    have hCast :
        (((α + xStar ⬝ᵥ (z - xBar) : ℝ) : ℝ) : EReal) ≤ (μ : EReal) := by
      exact_mod_cast hReal'
    have hEReal :
        h xBar + (((dotProductEquiv ℝ (Fin n) xStar) (z - xBar) : ℝ) : EReal) ≤ h z := by
      rw [hxBar, hzEq]
      simpa [dotProductEquiv_apply_apply] using hCast
    simpa [dotProductEquiv_apply_apply] using hEReal

/-- Restricting the auxiliary-set separator inequality to the slice
`μ = α` yields the normal-cone inequality for `-xStar` at `xBar`. -/
private theorem neg_mem_normalCone_of_cylinderSeparator
    {n : ℕ} (h : (Fin n → ℝ) → EReal) (C : Set (Fin n → ℝ))
    (α : ℝ) {xBar : Fin n → ℝ} (hxBarC : xBar ∈ C)
    (hα_lower : ∀ x ∈ C, (α : EReal) ≤ h x) (hxBar : h xBar = (α : EReal))
    (xStar : Fin n → ℝ) (β : ℝ)
    (hEq : α = xBar ⬝ᵥ xStar + β)
    (hsep_aux : ∀ p ∈ Set.restrictedLowerCylinder h C,
      p.2 ≤ p.1 ⬝ᵥ xStar + β) :
    -xStar ∈ ((dotProductEquiv ℝ (Fin n)) ⁻¹' normal_cone C xBar) := by
  -- First prove the corresponding statement in the dual space `normal_cone C xBar`.
  have hNormal : dotProductEquiv ℝ (Fin n) (-xStar) ∈ normal_cone C xBar := by
    refine (mem_normal_cone_iff).2 ?_
    constructor
    · exact hxBarC
    · intro z hzC
      have hAuxEq :
          Set.restrictedLowerCylinder h C =
            C ×ˢ Set.Iic α :=
        cylinder_eq
          (h := h) (C := C) α hxBarC hα_lower hxBar
      have hzPair : z ∈ C ∧ α ≤ α := ⟨hzC, le_rfl⟩
      have hzAux : (z, α) ∈ Set.restrictedLowerCylinder h C := by
        simpa [hAuxEq] using hzPair
      have hzSep : α ≤ z ⬝ᵥ xStar + β := hsep_aux (z, α) hzAux
      -- Substituting the contact equality isolates the normal-cone sign condition.
      have hzNonneg : 0 ≤ (z - xBar) ⬝ᵥ xStar := by
        calc
          0 = α - (xBar ⬝ᵥ xStar + β) := by simp [hEq]
          _ ≤ z ⬝ᵥ xStar - (xBar ⬝ᵥ xStar) := by linarith [hzSep]
          _ = (z - xBar) ⬝ᵥ xStar := by simp [sub_dotProduct]
      have hzNonneg' : 0 ≤ xStar ⬝ᵥ (z - xBar) := by
        simpa [dotProduct_comm] using hzNonneg
      simpa [dotProductEquiv_apply_apply] using neg_nonpos.mpr hzNonneg'
  -- Convert the dual-space statement back through `dotProductEquiv`.
  simpa [Set.mem_preimage, map_neg, dotProductEquiv_apply_apply] using hNormal

/-- An affine separator through a finite constrained minimum yields a subgradient
of the objective and the opposite normal to the feasible set. -/
theorem contact_subgradient_normal_of_separator
    {n : ℕ} (h : (Fin n → ℝ) → EReal) (C : Set (Fin n → ℝ))
    (hclosed : ERealFunction.ClosedConvexFunction h)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) h)
    (hCne : Set.Nonempty C) (hCclosed : IsClosed C) (hCconvex : Convex ℝ C)
    (α : ℝ) {xBar : Fin n → ℝ} (hxBarC : xBar ∈ C)
    (hα_lower : ∀ x ∈ C, (α : EReal) ≤ h x) (hxBar : h xBar = (α : EReal))
    (xStar : Fin n → ℝ) (β : ℝ)
    (hsep_epi : ∀ p ∈ epigraph (S := (Set.univ : Set (Fin n → ℝ))) h,
      p.1 ⬝ᵥ xStar + β ≤ p.2)
    (hsep_aux : ∀ p ∈ Set.restrictedLowerCylinder h C,
      p.2 ≤ p.1 ⬝ᵥ xStar + β) :
    α = xBar ⬝ᵥ xStar + β ∧
      dotProductEquiv ℝ (Fin n) xStar ∈ subgradientInequalitySet h xBar ∧
      -xStar ∈ ((dotProductEquiv ℝ (Fin n)) ⁻¹' normal_cone C xBar) := by
  -- First recover the contact equality from the two separator inequalities.
  have hEq : α = xBar ⬝ᵥ xStar + β :=
    contact_eq_of_separator
      (h := h) (C := C) α hxBarC hα_lower hxBar xStar β hsep_epi hsep_aux
  -- Then read each separator inequality in the geometric language of the corollary.
  refine ⟨hEq, ?_, ?_⟩
  · exact
      subgradient_of_epigraphSeparator
        (h := h) hproper α hxBar xStar β hEq hsep_epi
  · exact
      neg_mem_normalCone_of_cylinderSeparator
        (h := h) (C := C) α hxBarC hα_lower hxBar xStar β hEq hsep_aux

end ConstrainedMinimum
