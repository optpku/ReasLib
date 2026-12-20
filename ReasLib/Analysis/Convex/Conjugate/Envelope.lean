/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Zhiyan Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.Coordinate
public import ReasLib.Analysis.Convex.AffineMinorant.Envelope
public import ReasLib.Analysis.Convex.ProperFunctionOn
import ReasLib.Analysis.Convex.AffineMinorant.Proper
import ReasLib.LinearAlgebra.Matrix.Dual
public import ReasLib.Analysis.Convex.FunctionClosure
import ReasLib.Analysis.Convex.FunctionClosure.RelativeInterior
import ReasLib.Topology.Semicontinuity.Envelope
import ReasLib.LinearAlgebra.Matrix.DotProduct
import ReasLib.Data.EReal.RealBounds

/-!
# Fenchel biconjugation and closed convex envelopes

On a finite real coordinate space, the Fenchel biconjugate is the supremum
of the affine minorants of the original extended-real function. Taking the
closed convex envelope leaves the conjugate unchanged. For convex functions,
the module relates biconjugation to convex-function closure and shows that
conjugation is an involution on closed proper convex functions.

For that class, conjugation preserves evenness and the property of attaining
the infimum at the origin.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 12.
-/

public section

open scoped Matrix

/-- The Fenchel biconjugate coincides with `clConv`. -/
lemma fenchelConjugate_biconjugate_eq_clConv (n : Nat) (f : (Fin n → Real) → EReal) :
    ERealConvex.fenchelConjugate (ERealConvex.fenchelConjugate f) = clConv n f := by
  classical
  funext x
  let fStar : (Fin n → Real) → EReal := ERealConvex.fenchelConjugate f
  apply le_antisymm
  · -- `f** ≤ clConv`.
    unfold ERealConvex.fenchelConjugate
    refine sSup_le ?_
    rintro y ⟨b, rfl⟩
    -- Rewrite `⟪x,b⟫ - f*(b)` as a supremum over `β ≥ f*(b)`.
    have hrewrite :
        (((b ⬝ᵥ x : Real) : EReal) - fStar b) =
          sSup ((fun β : Real => ((x ⬝ᵥ b - β : Real) : EReal)) '' {β : Real | fStar b ≤ (β : EReal)}) := by
      -- Use commutativity of the dot product to match the `x ⬝ᵥ b` form.
      have : ((b ⬝ᵥ x : Real) : EReal) - fStar b = ((x ⬝ᵥ b : Real) : EReal) - fStar b := by
        simp [dotProduct_comm]
      simpa [this] using (EReal.sub_eq_sSup_image_sub_of_le (x := (x ⬝ᵥ b)) (a := fStar b))
    -- Every `β` satisfying `f*(b) ≤ β` yields an affine minorant of `f`, hence contributes to `clConv`.
    have hle : sSup ((fun β : Real => ((x ⬝ᵥ b - β : Real) : EReal)) '' {β : Real | fStar b ≤ (β : EReal)})
        ≤ clConv n f x := by
      refine sSup_le ?_
      rintro z ⟨β, hβ, rfl⟩
      have hminorant : ∀ y : Fin n → Real, ((y ⬝ᵥ b - β : Real) : EReal) ≤ f y := by
        exact (fenchelConjugate_le_coe_iff_affine_le (n := n) (f := f) (b := b) (μ := β)).1 hβ
      -- Build the corresponding affine map `y ↦ ⟪y,b⟫ - β`.
      let φ : (Fin n → Real) →ₗ[ℝ] Real :=
        { toFun := fun y => y ⬝ᵥ b
          map_add' := by
            intro y z
            -- linearity in the first argument via commutativity + `dotProduct_add`
            simp [dotProduct_comm, dotProduct_add]
          map_smul' := by
            intro c y
            -- scalar in the first argument via commutativity + `dotProduct_smul`
            simp [dotProduct_comm, dotProduct_smul, smul_eq_mul] }
      let hAff : AffineMap ℝ (Fin n → Real) Real :=
        { toFun := fun y => y ⬝ᵥ b - β
          linear := φ
          map_vadd' := by
            intro p v
            -- `v +ᵥ p = v + p` in a vector space
            simp [φ, dotProduct_comm, dotProduct_add, sub_eq_add_neg, add_assoc, add_left_comm,
              add_comm] }
      have hhAff : ∀ y : Fin n → Real, (hAff y : EReal) ≤ f y := by
        intro y
        simpa [hAff] using hminorant y
      have hxle : (hAff x : EReal) ≤ clConv n f x := affine_le_clConv (n := n) (f := f) hAff hhAff x
      simpa [hAff] using hxle
    have hmain : ((↑(b ⬝ᵥ x) : EReal) - fStar b) ≤ clConv n f x := by
      simpa [hrewrite] using hle
    simpa [fStar, ERealConvex.fenchelConjugate] using hmain
  · -- `clConv ≤ f**`.
    unfold clConv
    refine sSup_le ?_
    rintro y ⟨h, hh, rfl⟩
    -- Put `h` in normal form `x ↦ ⟪x,b⟫ - β`.
    rcases affineMap_exists_dotProduct_sub (h := h) with ⟨b, β, hb⟩
    have hβ : fStar b ≤ (β : EReal) := by
      -- Use the characterization of upper bounds of `f*`.
      have : ∀ x : Fin n → Real, ((x ⬝ᵥ b - β : Real) : EReal) ≤ f x := by
        intro x
        -- `hh x` is `h x ≤ f x`; rewrite `h x` using `hb`.
        simpa [hb x] using hh x
      exact (fenchelConjugate_le_coe_iff_affine_le (n := n) (f := f) (b := b) (μ := β)).2 this
    have hx_le : (h x : EReal) ≤ ((x ⬝ᵥ b : Real) : EReal) - fStar b := by
      -- `β` is an upper bound on `f*(b)`, so subtracting `β` is below subtracting `f*(b)`.
      have hsub :
          ((x ⬝ᵥ b : Real) : EReal) - (β : EReal) ≤ ((x ⬝ᵥ b : Real) : EReal) - fStar b := by
        -- `sub_le_sub` is antitone in the second argument.
        have := EReal.sub_le_sub (x := ((x ⬝ᵥ b : Real) : EReal)) (y := ((x ⬝ᵥ b : Real) : EReal))
          (z := (β : EReal)) (t := fStar b) le_rfl hβ
        simpa using this
      -- Rewrite `h x` as `⟪x,b⟫ - β`.
      simpa [hb x] using hsub
    -- This is one term in the supremum defining `f** x`.
    have hx_term : ((x ⬝ᵥ b : Real) : EReal) - fStar b ≤ ERealConvex.fenchelConjugate fStar x := by
      unfold ERealConvex.fenchelConjugate
      refine le_sSup ?_
      exact ⟨b, by simp [dotProduct_comm]⟩
    exact le_trans hx_le hx_term

/-- The conjugate of `clConv` agrees with the conjugate. -/
lemma fenchelConjugate_clConv_eq (n : Nat) (f : (Fin n → Real) → EReal) :
    ERealConvex.fenchelConjugate (clConv n f) = ERealConvex.fenchelConjugate f := by
  classical
  funext b
  refine EReal.eq_of_forall_le_coe_iff (a := ERealConvex.fenchelConjugate (clConv n f) b)
    (b := ERealConvex.fenchelConjugate f b) ?_
  intro μ
  -- Use the affine-minorant characterization for both sides.
  constructor
  · intro hμ
    -- `(clConv f)*(b) ≤ μ` gives the affine inequality against `clConv f`,
    -- and `clConv f ≤ f` transfers it to `f`.
    have hAff :
        ∀ x : Fin n → Real, ((x ⬝ᵥ b - μ : Real) : EReal) ≤ clConv n f x :=
      (fenchelConjugate_le_coe_iff_affine_le (n := n) (f := clConv n f) (b := b) (μ := μ)).1 hμ
    have hAff' : ∀ x : Fin n → Real, ((x ⬝ᵥ b - μ : Real) : EReal) ≤ f x := by
      intro x
      exact le_trans (hAff x) (clConv_le (n := n) (f := f) x)
    exact (fenchelConjugate_le_coe_iff_affine_le (n := n) (f := f) (b := b) (μ := μ)).2 hAff'
  · intro hμ
    -- Conversely, an affine minorant of `f` is an affine minorant of `clConv f`.
    have hAff :
        ∀ x : Fin n → Real, ((x ⬝ᵥ b - μ : Real) : EReal) ≤ f x :=
      (fenchelConjugate_le_coe_iff_affine_le (n := n) (f := f) (b := b) (μ := μ)).1 hμ
    -- Build the affine map `x ↦ ⟪x,b⟫ - μ` and use `affine_le_clConv`.
    let φ : (Fin n → Real) →ₗ[ℝ] Real :=
      { toFun := fun y => y ⬝ᵥ b
        map_add' := by
          intro y z
          simp [dotProduct_comm, dotProduct_add]
        map_smul' := by
          intro c y
          simp [dotProduct_comm, dotProduct_smul, smul_eq_mul] }
    let hAffMap : AffineMap ℝ (Fin n → Real) Real :=
      { toFun := fun y => y ⬝ᵥ b - μ
        linear := φ
        map_vadd' := by
          intro p v
          simp [φ, dotProduct_comm, dotProduct_add, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] }
    have hhAffMap : ∀ y : Fin n → Real, (hAffMap y : EReal) ≤ f y := by
      intro y
      simpa [hAffMap] using hAff y
    have hle_cl : ∀ x : Fin n → Real, ((x ⬝ᵥ b - μ : Real) : EReal) ≤ clConv n f x := by
      intro x
      have := affine_le_clConv (n := n) (f := f) hAffMap hhAffMap x
      simpa [hAffMap] using this
    exact (fenchelConjugate_le_coe_iff_affine_le (n := n) (f := clConv n f) (b := b) (μ := μ)).2 hle_cl

/-- A proper convex function has a proper Fenchel conjugate. -/
lemma proper_fenchelConjugate_of_proper (n : Nat) {f : (Fin n → Real) → EReal}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f) :
    ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (ERealConvex.fenchelConjugate f) := by
  classical
  have hclosed := fenchelConjugate_closedConvex (n := n) (f := f)
  have hconv : ConvexFunction (ERealConvex.fenchelConjugate f) := hclosed.2
  have hconvOn : ConvexFunctionOn (Set.univ : Set (Fin n → Real)) (ERealConvex.fenchelConjugate f) := by
    simpa [ConvexFunction] using hconv
  -- A linear lower bound on `f` gives a finite point for `f*`.
  obtain ⟨b, β, hb⟩ := properConvexFunctionOn_exists_linear_lowerBound (n := n) (f := f) hf
  have hb' : ∀ x : Fin n → Real, ((x ⬝ᵥ b - β : Real) : EReal) ≤ f x := by
    intro x
    simpa [ge_iff_le] using hb x
  have hbstar : ERealConvex.fenchelConjugate f b ≤ (β : EReal) :=
    (fenchelConjugate_le_coe_iff_affine_le (n := n) (f := f) (b := b) (μ := β)).2 hb'
  have hne_epi : Set.Nonempty (epigraph (Set.univ : Set (Fin n → Real)) (ERealConvex.fenchelConjugate f)) := by
    refine ⟨(b, β), ?_⟩
    exact (mem_epigraph_univ_iff (f := ERealConvex.fenchelConjugate f)).2 (by simpa using hbstar)
  -- `f*` never takes the value `⊥` if `f` is finite somewhere.
  obtain ⟨x0, r0, hx0⟩ := properConvexFunctionOn_exists_finite_point (n := n) (f := f) hf
  have hnotbot : ∀ xStar : Fin n → Real, ERealConvex.fenchelConjugate f xStar ≠ (⊥ : EReal) := by
    intro xStar hbot
    have hterm_le : ((x0 ⬝ᵥ xStar : Real) : EReal) - f x0 ≤ ERealConvex.fenchelConjugate f xStar := by
      unfold ERealConvex.fenchelConjugate
      exact le_sSup ⟨x0, rfl⟩
    have hterm_ne : ((x0 ⬝ᵥ xStar : Real) : EReal) - f x0 ≠ (⊥ : EReal) := by
      simpa [hx0] using (EReal.coe_ne_bot (x0 ⬝ᵥ xStar - r0))
    have hterm_le_bot : ((x0 ⬝ᵥ xStar : Real) : EReal) - f x0 ≤ (⊥ : EReal) := by
      simpa [hbot] using hterm_le
    have : ((x0 ⬝ᵥ xStar : Real) : EReal) - f x0 = (⊥ : EReal) :=
      le_antisymm hterm_le_bot bot_le
    exact hterm_ne this
  refine ⟨hconvOn, hne_epi, ?_⟩
  intro x hx
  exact hnotbot x

/-- Properness is preserved by Fenchel conjugation (for convex functions). -/
lemma fenchelConjugate_proper_iff (n : Nat) (f : (Fin n → Real) → EReal) (hf : ConvexFunction f) :
    ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (ERealConvex.fenchelConjugate f) ↔
      ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f := by
  classical
  constructor
  · intro hfStar
    -- `f*` proper implies `f**` proper.
    have hproper_bi :
        ProperConvexFunctionOn (Set.univ : Set (Fin n → Real))
          (ERealConvex.fenchelConjugate (ERealConvex.fenchelConjugate f)) :=
      proper_fenchelConjugate_of_proper (n := n) (f := ERealConvex.fenchelConjugate f) hfStar
    -- Rewrite `f**` as `clConv f`.
    have hbiconj : ERealConvex.fenchelConjugate (ERealConvex.fenchelConjugate f) = clConv n f :=
      fenchelConjugate_biconjugate_eq_clConv (n := n) (f := f)
    have hclProper :
        ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (clConv n f) := by
      simpa [hbiconj] using hproper_bi
    -- From properness of `clConv f`, deduce `f` is proper (using convexity of `f`).
    have hnotbot_f : ∀ x : Fin n → Real, f x ≠ (⊥ : EReal) := by
      intro x hx
      have hle : clConv n f x ≤ f x := (clConv_le (n := n) (f := f) x)
      have hbot : clConv n f x = (⊥ : EReal) := by
        exact le_antisymm (by simpa [hx] using hle) bot_le
      exact (hclProper.2.2 x (by simp)) hbot
    have hnot_all_top : ¬ (∀ x : Fin n → Real, f x = ⊤) := by
      intro hall
      have hcltop : clConv n f = (fun _ : Fin n → Real => (⊤ : EReal)) :=
        clConv_eq_const_top_of_forall_eq_top (n := n) (f := f) hall
      rcases hclProper.2.1 with ⟨p, hp⟩
      -- But the epigraph of a constant `⊤` function is empty.
      have : p ∈ (epigraph (Set.univ : Set (Fin n → Real)) (fun _ : Fin n → Real => (⊤ : EReal))) := by
        simpa [hcltop] using hp
      simp [epigraph] at this
    obtain ⟨x0, hx0_top⟩ := not_forall.1 hnot_all_top
    have hx0_ne_bot : f x0 ≠ (⊥ : EReal) := hnotbot_f x0
    -- Build a point in the epigraph using the finite value at `x0`.
    set r0 : Real := (f x0).toReal
    have hr0 : f x0 = (r0 : EReal) := by
      have hx0_ne_top : f x0 ≠ (⊤ : EReal) := by
        intro htop
        exact hx0_top (by simp [htop])
      simpa [r0] using (EReal.coe_toReal (x := f x0) hx0_ne_top hx0_ne_bot).symm
    have hne_epi : Set.Nonempty (epigraph (Set.univ : Set (Fin n → Real)) f) := by
      refine ⟨(x0, r0), ?_⟩
      exact (mem_epigraph_univ_iff (f := f)).2 (by simp [hr0])
    refine ⟨?_, hne_epi, ?_⟩
    · simpa [ConvexFunction] using hf
    · intro x hx
      exact hnotbot_f x
  · intro hfProper
    exact proper_fenchelConjugate_of_proper (n := n) (f := f) hfProper

/-- The conjugate of a convex extended-real function on a finite real coordinate space is
lower semicontinuous and convex, and is proper exactly when the function is proper.
Conjugating the affine-minorant envelope gives the original conjugate, and the biconjugate
equals the affine-minorant envelope. -/
theorem fenchelConjugate_closedConvex_proper_iff_and_biconjugate (n : Nat)
    (f : (Fin n → Real) → EReal) (hf : ConvexFunction f) :
    (LowerSemicontinuous (ERealConvex.fenchelConjugate f) ∧ ConvexFunction (ERealConvex.fenchelConjugate f)) ∧
      (ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (ERealConvex.fenchelConjugate f) ↔
        ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f) ∧
        ERealConvex.fenchelConjugate (clConv n f) = ERealConvex.fenchelConjugate f ∧
          ERealConvex.fenchelConjugate (ERealConvex.fenchelConjugate f) = clConv n f := by
  have hclosed : LowerSemicontinuous (ERealConvex.fenchelConjugate f) ∧ ConvexFunction (ERealConvex.fenchelConjugate f) :=
    fenchelConjugate_closedConvex (n := n) (f := f)
  have hproper :
      ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (ERealConvex.fenchelConjugate f) ↔
        ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f :=
    fenchelConjugate_proper_iff (n := n) (f := f) hf
  have hcl : ERealConvex.fenchelConjugate (clConv n f) = ERealConvex.fenchelConjugate f :=
    fenchelConjugate_clConv_eq (n := n) (f := f)
  have hbiconj : ERealConvex.fenchelConjugate (ERealConvex.fenchelConjugate f) = clConv n f :=
    fenchelConjugate_biconjugate_eq_clConv (n := n) (f := f)
  exact ⟨hclosed, hproper, hcl, hbiconj⟩

/-- A lower semicontinuous convex function that never takes the value `-∞` equals its Fenchel
biconjugate. -/
lemma fenchelConjugate_biconjugate_eq_of_closedConvex (n : Nat) (f : (Fin n → Real) → EReal)
    (hf_closed : LowerSemicontinuous f) (hf_convex : ConvexFunction f)
    (hf_ne_bot : ∀ x : Fin n → Real, f x ≠ (⊥ : EReal)) :
    ERealConvex.fenchelConjugate (ERealConvex.fenchelConjugate f) = f := by
  classical
  by_cases hall_top : ∀ x : Fin n → Real, f x = (⊤ : EReal)
  · have hf : f = constPosInf n := by
      funext x
      simp [constPosInf, hall_top x]
    simp [hf, fenchelConjugate_constPosInf, fenchelConjugate_constNegInf]
  · have hx : ∃ x : Fin n → Real, f x ≠ (⊤ : EReal) := by
      simpa [not_forall] using hall_top
    rcases hx with ⟨x0, hx0⟩
    have hx0_ne_bot : f x0 ≠ (⊥ : EReal) := hf_ne_bot x0
    have hcoe : ((f x0).toReal : EReal) = f x0 :=
      EReal.coe_toReal (x := f x0) hx0 hx0_ne_bot
    have hne_epi :
        Set.Nonempty (epigraph (S := (Set.univ : Set (Fin n → Real))) f) := by
      refine ⟨(x0, (f x0).toReal), ?_⟩
      refine ⟨by trivial, ?_⟩
      -- `f x0` is a real value, hence below its `toReal` coercion.
      simp [hcoe]
    have hf_proper : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f := by
      refine ⟨?_, hne_epi, ?_⟩
      · simpa [ConvexFunction] using hf_convex
      · intro x hx
        simpa using hf_ne_bot x
    have hbiconj : ERealConvex.fenchelConjugate (ERealConvex.fenchelConjugate f) = clConv n f :=
      fenchelConjugate_biconjugate_eq_clConv (n := n) (f := f)
    have hcl : clConv n f = f :=
      clConv_eq_of_closedProperConvex (n := n) (f := f) (hf_closed := hf_closed)
        (hf_proper := hf_proper)
    simp [hbiconj, hcl]

/-- Fenchel conjugation is an involutive bijection of the lower semicontinuous
proper convex functions on a finite real coordinate space. -/
theorem fenchelConjugate_symm_bijOn_closedProperConvex (n : Nat) :
    Set.BijOn (fun f : (Fin n → Real) → EReal => ERealConvex.fenchelConjugate f)
        {f :
            (Fin n → Real) → EReal |
          LowerSemicontinuous f ∧ ConvexFunction f ∧
            ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f}
        {f :
            (Fin n → Real) → EReal |
          LowerSemicontinuous f ∧ ConvexFunction f ∧
            ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f} ∧
      ∀ f : (Fin n → Real) → EReal,
        (LowerSemicontinuous f ∧ ConvexFunction f ∧
            ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f) →
          ERealConvex.fenchelConjugate (ERealConvex.fenchelConjugate f) = f := by
  classical
  have hbiconj :
      ∀ f : (Fin n → Real) → EReal,
        (LowerSemicontinuous f ∧ ConvexFunction f ∧
            ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f) →
          ERealConvex.fenchelConjugate (ERealConvex.fenchelConjugate f) = f := by
    intro f hf
    have h :=
      fenchelConjugate_closedConvex_proper_iff_and_biconjugate (n := n) (f := f) hf.2.1
    have hb : ERealConvex.fenchelConjugate (ERealConvex.fenchelConjugate f) = clConv n f := h.2.2.2
    have hcl : clConv n f = f :=
      clConv_eq_of_closedProperConvex (n := n) (f := f) (hf_closed := hf.1) (hf_proper := hf.2.2)
    simpa [hcl] using hb
  refine ⟨?_, hbiconj⟩
  refine ⟨?_, ?_⟩
  · intro f hf
    have h :=
      fenchelConjugate_closedConvex_proper_iff_and_biconjugate (n := n) (f := f) hf.2.1
    refine ⟨h.1.1, h.1.2, ?_⟩
    exact (h.2.1).2 hf.2.2
  · refine ⟨?_, ?_⟩
    · intro f₁ hf₁ f₂ hf₂ hEq
      have hEq' :=
        congrArg (fun g : (Fin n → Real) → EReal => ERealConvex.fenchelConjugate g) hEq
      simpa [hbiconj f₁ hf₁, hbiconj f₂ hf₂] using hEq'
    · intro g hg
      refine ⟨ERealConvex.fenchelConjugate g, ?_, ?_⟩
      · have h :=
          fenchelConjugate_closedConvex_proper_iff_and_biconjugate (n := n) (f := g) hg.2.1
        exact ⟨h.1.1, h.1.2, (h.2.1).2 hg.2.2⟩
      · simpa using (hbiconj g hg)

/-- Taking the convex-function closure does not change the Fenchel conjugate. -/
lemma fenchelConjugate_eq_of_convexFunctionClosure (n : Nat) (f : (Fin n → Real) → EReal) :
    ERealConvex.fenchelConjugate (convexFunctionClosure f) = ERealConvex.fenchelConjugate f := by
  classical
  -- Compare by real upper bounds using the affine-inequality characterization.
  funext b
  refine
    EReal.eq_of_forall_le_coe_iff (a := ERealConvex.fenchelConjugate (convexFunctionClosure f) b)
      (b := ERealConvex.fenchelConjugate f b) (fun μ => ?_)
  by_cases hnotbot : ∀ x, f x ≠ (⊥ : EReal)
  · have hcl : convexFunctionClosure f = ERealFunction.lowerSemicontinuousEnvelope f := by
      simp [convexFunctionClosure, hnotbot, lowerSemicontinuousHull_eq_envelope]
    have hspec := ERealFunction.lowerSemicontinuousHull_isGreatest f
    constructor
    · intro hμ
      -- `cl f ≤ f`, so an affine inequality against `cl f` transfers to `f`.
      have hAffine :
          ∀ x : Fin n → Real, ((x ⬝ᵥ b - μ : Real) : EReal) ≤ ERealFunction.lowerSemicontinuousEnvelope f x := by
        simpa [hcl] using
          (fenchelConjugate_le_coe_iff_affine_le (n := n) (f := convexFunctionClosure f) (b := b)
                (μ := μ)).1 hμ
      have hle : ∀ x : Fin n → Real, ((x ⬝ᵥ b - μ : Real) : EReal) ≤ f x := by
        intro x
        exact le_trans (hAffine x) (hspec.1.2 x)
      exact (fenchelConjugate_le_coe_iff_affine_le (n := n) (f := f) (b := b) (μ := μ)).2 hle
    · intro hμ
      -- Any affine minorant of `f` is lower semicontinuous, hence bounded above by the
      -- lower semicontinuous hull.
      have hle : ∀ x : Fin n → Real, ((x ⬝ᵥ b - μ : Real) : EReal) ≤ f x := by
        exact (fenchelConjugate_le_coe_iff_affine_le (n := n) (f := f) (b := b) (μ := μ)).1 hμ
      have hlsc :
          LowerSemicontinuous (fun x : Fin n → Real => ((x ⬝ᵥ b - μ : Real) : EReal)) := by
        have hcont₁ : Continuous (fun x : Fin n → Real => b ⬝ᵥ x) :=
          continuous_dotProduct_const (x := b)
        have hcont₂ : Continuous (fun x : Fin n → Real => x ⬝ᵥ b) := by
          simpa [dotProduct_comm] using hcont₁
        have hcont₃ : Continuous (fun x : Fin n → Real => (x ⬝ᵥ b : Real) - μ) :=
          hcont₂.sub continuous_const
        have hcont₄ :
            Continuous (fun x : Fin n → Real => ((x ⬝ᵥ b - μ : Real) : EReal)) := by
          simpa using (EReal.continuous_coe_iff (f := fun x : Fin n → Real => (x ⬝ᵥ b : Real) - μ)).2
            hcont₃
        exact hcont₄.lowerSemicontinuous
      have hle_hull :
          ∀ x : Fin n → Real, ((x ⬝ᵥ b - μ : Real) : EReal) ≤ ERealFunction.lowerSemicontinuousEnvelope f x := by
        exact hspec.2 ⟨hlsc, hle⟩
      -- Convert back via the affine-inequality characterization.
      have hle_hull' :
          ∀ x : Fin n → Real, ((x ⬝ᵥ b - μ : Real) : EReal) ≤ convexFunctionClosure f x := by
        simpa [hcl] using hle_hull
      simpa using
        (fenchelConjugate_le_coe_iff_affine_le (n := n) (f := convexFunctionClosure f) (b := b)
              (μ := μ)).2 hle_hull'
  · -- If `f` attains `⊥`, then `f*` is identically `⊤`, and so is `(cl f)*`.
    have hexists : ∃ x, f x = (⊥ : EReal) := by
      push_neg at hnotbot
      exact hnotbot
    have htop_f : ERealConvex.fenchelConjugate f b = ⊤ := by
      unfold ERealConvex.fenchelConjugate
      rcases hexists with ⟨x0, hx0⟩
      have hmem :
          (⊤ : EReal) ∈ Set.range (fun x : Fin n → Real => ((x ⬝ᵥ b : Real) : EReal) - f x) :=
        ⟨x0, by simp [hx0]⟩
      exact top_unique (le_sSup hmem)
    have hcl : convexFunctionClosure f = fun _ : (Fin n → Real) => (⊥ : EReal) := by
      exact convexFunctionClosure_eq_bot_of_exists_bot (f := f) hexists
    have htop_cl : ERealConvex.fenchelConjugate (convexFunctionClosure f) b = ⊤ := by
      -- Reduce to the constant `⊥` case by exhibiting `⊤` in the range.
      unfold ERealConvex.fenchelConjugate
      have hmem :
          (⊤ : EReal) ∈
            Set.range (fun x : Fin n → Real =>
              ((x ⬝ᵥ b : Real) : EReal) - (convexFunctionClosure f) x) :=
        ⟨0, by simp [hcl]⟩
      exact top_unique (le_sSup hmem)
    simp [htop_f, htop_cl]

namespace ERealConvex

/-- The Fenchel biconjugate of a convex function agrees with its convex-function closure,
including for improper functions. -/
lemma biconjugate_eq_convexFunctionClosure {n : Nat}
    {f : (Fin n → ℝ) → EReal} (hf : ConvexFunction f) :
    fenchelConjugate (fenchelConjugate f) = convexFunctionClosure f := by
  classical
  have hconj_bot :
      fenchelConjugate (fun _ : Fin n → ℝ => (⊥ : EReal)) = fun _ => (⊤ : EReal) := by
    exact fenchelConjugate_constNegInf n
  have hconj_top :
      fenchelConjugate (fun _ : Fin n → ℝ => (⊤ : EReal)) = fun _ => (⊥ : EReal) := by
    exact fenchelConjugate_constPosInf n
  by_cases hbot : ∃ x, f x = (⊥ : EReal)
  · have hcl : convexFunctionClosure f = fun _ => (⊥ : EReal) :=
      convexFunctionClosure_eq_bot_of_exists_bot (f := f) hbot
    calc
      fenchelConjugate (fenchelConjugate f) =
          fenchelConjugate (fenchelConjugate (convexFunctionClosure f)) := by
            exact congrArg (fenchelConjugate) (fenchelConjugate_eq_of_convexFunctionClosure n f).symm
      _ = fun _ => (⊥ : EReal) := by
            simp [hcl, hconj_bot, hconj_top]
      _ = convexFunctionClosure f := by
            simp [hcl]
  · by_cases hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f
    · have hcl :=
        convexFunctionClosure_closed_properConvexFunctionOn_and_agrees_on_ri (f := f) hproper
      have hclosed : ERealFunction.ClosedConvexFunction (convexFunctionClosure f) := hcl.1.1
      have hne_bot : ∀ x : Fin n → ℝ, convexFunctionClosure f x ≠ (⊥ : EReal) := by
        intro x
        exact hcl.1.2.2.2 x (by simp)
      have hbiconj :
          fenchelConjugate (fenchelConjugate (convexFunctionClosure f)) =
            convexFunctionClosure f :=
        fenchelConjugate_biconjugate_eq_of_closedConvex (n := n)
          (f := convexFunctionClosure f) (hf_closed := hclosed.2) (hf_convex := hclosed.1)
          (hf_ne_bot := hne_bot)
      calc
        fenchelConjugate (fenchelConjugate f) =
            fenchelConjugate (fenchelConjugate (convexFunctionClosure f)) := by
              exact congrArg (fenchelConjugate) (fenchelConjugate_eq_of_convexFunctionClosure n f).symm
        _ = convexFunctionClosure f := hbiconj
    · have hconv_on : ConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f := by
        simpa [ConvexFunction] using hf
      have himproper : ImproperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f :=
        ⟨hconv_on, hproper⟩
      have hcase :=
        improperConvexFunctionOn_cases_epigraph_empty_or_bot
          (S := (Set.univ : Set (Fin n → ℝ))) (f := f) himproper
      have hne_epi :
          ¬ Set.Nonempty (epigraph (Set.univ : Set (Fin n → ℝ)) f) := by
        rcases hcase with hcase | hcase
        · exact hcase
        · rcases hcase with ⟨x, -, hx⟩
          exact (hbot ⟨x, hx⟩).elim
      have htop : f = fun _ => (⊤ : EReal) := by
        funext x
        exact epigraph_empty_imp_forall_top (f := f) hne_epi x (by simp)
      have hcl : convexFunctionClosure f = fun _ => (⊤ : EReal) := by
        simpa [htop] using (convexFunctionClosure_const_top (n := n))
      calc
        fenchelConjugate (fenchelConjugate f) =
            fenchelConjugate (fenchelConjugate (convexFunctionClosure f)) := by
              exact congrArg (fenchelConjugate) (fenchelConjugate_eq_of_convexFunctionClosure n f).symm
        _ = fun _ => (⊤ : EReal) := by
              simp [hcl, hconj_bot, hconj_top]
        _ = convexFunctionClosure f := by
              simp [hcl]

/-- For closed proper convex `f`, the infimum of the Fenchel conjugate is `-f 0`. -/
lemma iInf_fenchelConjugate_eq_neg_eval_zero (n : Nat) (f : (Fin n → Real) → EReal)
    (hf_closed : LowerSemicontinuous f) (hf_convex : ConvexFunction f)
    (hf_proper : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f) :
    (iInf fun xStar : Fin n → Real => ERealConvex.fenchelConjugate f xStar) = -f 0 := by
  have hbiconj := fenchelConjugate_biconjugate_eq_of_closedConvex n f hf_closed hf_convex
    (fun x => hf_proper.2.2 x (Set.mem_univ x))
  have h0 : f 0 = -(iInf fun xStar : Fin n → Real => ERealConvex.fenchelConjugate f xStar) := by
    rw [← congrFun hbiconj 0]
    exact fenchelConjugate_zero_eq_neg_iInf n (ERealConvex.fenchelConjugate f)
  simpa using (congrArg Neg.neg h0).symm

/-- Let `f` be a closed proper convex function on `ℝ^n`. Then
`inf_x f x = f 0 = 0` if and only if `inf_{x*} f* x* = f* 0 = 0`, where `f*` is the Fenchel
conjugate. -/
theorem inf_eq_at_zero_iff_conjugate_inf_eq_at_zero (n : Nat) (f : (Fin n → Real) → EReal)
    (hf_closed : LowerSemicontinuous f) (hf_convex : ConvexFunction f)
    (hf_proper : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f) :
    ((iInf fun x : Fin n → Real => f x) = f 0 ∧ f 0 = 0) ↔
      ((iInf fun xStar : Fin n → Real => ERealConvex.fenchelConjugate f xStar) =
            ERealConvex.fenchelConjugate f 0 ∧
          ERealConvex.fenchelConjugate f 0 = 0) := by
  constructor
  · rintro ⟨hinf_eq, hf0⟩
    have hinf0 : (iInf fun x : Fin n → Real => f x) = 0 := by
      simpa [hf0] using hinf_eq
    have hconj0 : ERealConvex.fenchelConjugate f 0 = 0 := by
      rw [fenchelConjugate_zero_eq_neg_iInf (n := n) (f := f), hinf0]
      simp
    have hinf_conj0 : (iInf fun xStar : Fin n → Real => ERealConvex.fenchelConjugate f xStar) = 0 := by
      rw [iInf_fenchelConjugate_eq_neg_eval_zero (n := n) (f := f) hf_closed hf_convex hf_proper,
        hf0]
      simp
    refine ⟨?_, hconj0⟩
    simp [hinf_conj0, hconj0]
  · rintro ⟨hinf_eq, hconj0⟩
    have hinf_conj0 : (iInf fun xStar : Fin n → Real => ERealConvex.fenchelConjugate f xStar) = 0 := by
      simpa [hconj0] using hinf_eq
    have hf0 : f 0 = 0 := by
      have h :
          (iInf fun xStar : Fin n → Real => ERealConvex.fenchelConjugate f xStar) = -f 0 :=
        iInf_fenchelConjugate_eq_neg_eval_zero (n := n) (f := f) hf_closed hf_convex hf_proper
      have hneg : -f 0 = 0 := by
        calc
          -f 0 = (iInf fun xStar : Fin n → Real => ERealConvex.fenchelConjugate f xStar) := by simpa using h.symm
          _ = 0 := hinf_conj0
      simpa [neg_neg] using congrArg Neg.neg hneg
    have hinf0 : (iInf fun x : Fin n → Real => f x) = 0 := by
      have h0 :
          ERealConvex.fenchelConjugate f 0 = - (iInf fun x : Fin n → Real => f x) :=
        fenchelConjugate_zero_eq_neg_iInf (n := n) (f := f)
      have hneg : - (iInf fun x : Fin n → Real => f x) = 0 := by
        calc
          - (iInf fun x : Fin n → Real => f x) = ERealConvex.fenchelConjugate f 0 := by simpa using h0.symm
          _ = 0 := hconj0
      simpa [neg_neg] using congrArg Neg.neg hneg
    refine ⟨?_, hf0⟩
    simp [hinf0, hf0]

/-- If a convex function has an even Fenchel conjugate, its closed convex envelope
`clConv n f` is even. -/
lemma even_clConv_of_even_fenchelConjugate (n : Nat) {f : (Fin n → Real) → EReal}
    (hf_convex : ConvexFunction f) (hEvenConj : Function.Even (ERealConvex.fenchelConjugate f)) :
    Function.Even (clConv n f) := by
  rw [← (fenchelConjugate_closedConvex_proper_iff_and_biconjugate n f hf_convex).2.2.2]
  exact fenchelConjugate_even_of_even n hEvenConj

/-- For closed proper convex `f`, evenness of its Fenchel conjugate implies evenness of `f`. -/
lemma even_of_even_fenchelConjugate_of_closedProperConvex (n : Nat) {f : (Fin n → Real) → EReal}
    (hf_closed : LowerSemicontinuous f) (hf_convex : ConvexFunction f)
    (hf_proper : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f)
    (hEvenConj : Function.Even (ERealConvex.fenchelConjugate f)) : Function.Even f := by
  have hbiconj := fenchelConjugate_biconjugate_eq_of_closedConvex n f hf_closed hf_convex
    (fun x => hf_proper.2.2 x (Set.mem_univ x))
  rw [← hbiconj]
  exact fenchelConjugate_even_of_even n hEvenConj

/-- A lower semicontinuous proper convex function is even if and only if its Fenchel
conjugate is even. -/
theorem even_iff_fenchelConjugate_even (n : Nat)
    (f : (Fin n → Real) → EReal)
    (hf_closed : LowerSemicontinuous f)
    (hf_convex : ConvexFunction f)
    (hf_proper : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f) :
    Function.Even f ↔ Function.Even (ERealConvex.fenchelConjugate f) := by
  exact ⟨fenchelConjugate_even_of_even n,
    even_of_even_fenchelConjugate_of_closedProperConvex n hf_closed hf_convex hf_proper⟩

end ERealConvex

/-- A nonnegative closed convex coordinate function vanishing at zero equals its
Fenchel biconjugate. -/
lemma fenchelConjugate_biconjugate_eq_of_nonneg_closedConvex_zero {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_closed : ERealFunction.ClosedConvexFunction f) (hf0 : f 0 = 0) :
    ERealConvex.fenchelConjugate (ERealConvex.fenchelConjugate f) = f := by
  clear hf0
  have hbot_lt_zero : (⊥ : EReal) < 0 := EReal.bot_lt_coe (0 : ℝ)
  exact fenchelConjugate_biconjugate_eq_of_closedConvex n f hf_closed.2 hf_closed.1
    (fun x => ne_bot_of_gt (hbot_lt_zero.trans_le (hf_nonneg x)))
