/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yuhao Jiang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.EReal.Operations
public import Mathlib.LinearAlgebra.Dual.Defs
public import ReasLib.Analysis.Convex.ProperFunction

/-!
# Fenchel conjugation under a bilinear pairing

`fenchelConjugateBilin` takes the supremum of `p x y - f x` over `x`
for a real bilinear pairing `p` and an extended-real-valued function `f`.
Pointwise upper bounds on this supremum give affine minorants of `f`.
Conjugation reverses order and, for proper functions, the biconjugate lies
below the original function and the triconjugate equals the conjugate.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 12.
-/

@[expose] public section

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The (Fenchel–Legendre) conjugate of an `EReal`-valued function with respect to a bilinear
pairing `p`, defined as `sup_x (p x y - f x)`. -/
noncomputable def fenchelConjugateBilin {F : Type*} [AddCommGroup F] [Module ℝ F]
    (p : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal) : F → EReal :=
  fun y => sSup (Set.range fun x => (p x y : EReal) - f x)

/-- At `y`, the Fenchel conjugate under the pairing `p` is the supremum over `x`
of the pairing value `p x y` minus `f x`. -/
theorem fenchelConjugateBilin_apply {F : Type*} [AddCommGroup F] [Module ℝ F]
    (p : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal) (y : F) :
    fenchelConjugateBilin p f y = sSup (Set.range fun x => (p x y : EReal) - f x) :=
  rfl

/-- The Fenchel conjugate at `y` is bounded above by `b` exactly when every
pairing value `p x y` minus `f x` is bounded above by `b`. -/
theorem fenchelConjugateBilin_le_iff {F : Type*} [AddCommGroup F] [Module ℝ F]
    (p : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal) (y : F) (b : EReal) :
    fenchelConjugateBilin p f y ≤ b ↔ ∀ x, (p x y : EReal) - f x ≤ b := by
  rw [fenchelConjugateBilin_apply, sSup_le_iff]
  constructor
  · intro h x
    exact h _ (Set.mem_range_self x)
  · rintro h _ ⟨x, rfl⟩
    exact h x

/-- The conjugate under a real bilinear pairing is nonpositive at `y` exactly when
the functional `x ↦ p x y` is dominated by `f` everywhere, including at infinite values. -/
theorem fenchelConjugateBilin_le_zero_iff {F : Type*} [AddCommGroup F] [Module ℝ F]
    (p : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal) (y : F) :
    fenchelConjugateBilin p f y ≤ 0 ↔ ∀ x, (p x y : EReal) ≤ f x := by
  rw [fenchelConjugateBilin_apply]
  constructor
  · intro h x
    exact EReal.sub_nonpos.mp ((le_sSup (Set.mem_range_self x)).trans h)
  · intro h
    refine sSup_le ?_
    rintro _ ⟨x, rfl⟩
    exact EReal.sub_nonpos.mpr (h x)

/-- If the conjugate is nonpositive at `y`, then the pairing with `y` is
nonpositive on the zero sublevel set of the primal function. -/
theorem fenchelConjugateBilin_pairing_nonpos_on_zeroSublevel
    {F : Type*} [AddCommGroup F] [Module ℝ F]
    (p : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f : E → EReal} {y : F}
    (hy : fenchelConjugateBilin p f y ≤ 0) {x : E} (hx : f x ≤ 0) :
    p x y ≤ 0 := by
  have h := ((fenchelConjugateBilin_le_zero_iff p f y).mp hy x).trans hx
  exact EReal.coe_le_coe_iff.mp (by simpa only [EReal.coe_zero] using h)

/-- If the pairing with `d` is nonpositive on the effective domain of `f`, its
Fenchel conjugate under that pairing weakly decreases on translation by `d`. -/
theorem fenchelConjugateBilin_add_le_of_nonpos_on_domain {F : Type*}
    [AddCommGroup F] [Module ℝ F] (p : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal)
    (d : F) (hd : ∀ x ∈ effective_domain f, p x d ≤ 0) (y : F) :
    fenchelConjugateBilin p f (y + d) ≤ fenchelConjugateBilin p f y := by
  rw [fenchelConjugateBilin_apply, fenchelConjugateBilin_apply]
  refine sSup_le ?_
  rintro _ ⟨x, rfl⟩
  by_cases hx : x ∈ effective_domain f
  · have hreal : p x (y + d) ≤ p x y := by
      rw [map_add]
      exact add_le_of_nonpos_right (hd x hx)
    have hterm : (p x (y + d) : EReal) - f x ≤ (p x y : EReal) - f x :=
      EReal.sub_le_sub (EReal.coe_le_coe hreal) le_rfl
    exact hterm.trans (le_sSup ⟨x, rfl⟩)
  · have hxTop : f x = ⊤ := le_antisymm le_top (not_lt.mp (fun h => hx (mem_effective_domain.mpr h)))
    simp [hxTop]

/-- The Fenchel conjugate of a proper extended-real-valued function under any
real bilinear pairing is everywhere strictly above bottom. -/
theorem fenchelConjugateBilin_ne_bot_of_proper {F : Type*}
    [AddCommGroup F] [Module ℝ F] (p : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal)
    (hf : IsProperExtendedRealFunction f) (y : F) :
    fenchelConjugateBilin p f y ≠ ⊥ := by
  obtain ⟨x, hx⟩ := hf.effective_domain_nonempty
  have hxreal := EReal.coe_toReal (ne_of_lt (mem_effective_domain.mp hx)) (hf.ne_bot x)
  have hle : (p x y : EReal) - f x ≤ fenchelConjugateBilin p f y := by
    rw [fenchelConjugateBilin_apply]
    exact le_sSup ⟨x, rfl⟩
  rw [← hxreal, ← EReal.coe_sub] at hle
  exact ne_of_gt ((EReal.bot_lt_coe _).trans_le hle)

/-- The Fenchel conjugate under a real bilinear pairing reverses the pointwise order
on extended-real-valued functions. -/
theorem fenchelConjugateBilin_antitone {F : Type*} [AddCommGroup F] [Module ℝ F]
    (p : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) : Antitone (fenchelConjugateBilin p) := by
  intro f g hfg y
  rw [fenchelConjugateBilin_apply, fenchelConjugateBilin_apply]
  refine sSup_le ?_
  rintro _ ⟨x, rfl⟩
  exact (EReal.sub_le_sub le_rfl (hfg x)).trans (le_sSup ⟨x, rfl⟩)

/-- Conjugating a proper extended-real-valued function under a real bilinear pairing
and then under its flip gives a function bounded above by the original function. -/
theorem fenchelConjugateBilin_biconjugate_le_of_proper {F : Type*}
    [AddCommGroup F] [Module ℝ F] (p : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f : E → EReal}
    (hf : IsProperExtendedRealFunction f) :
    fenchelConjugateBilin p.flip (fenchelConjugateBilin p f) ≤ f := by
  intro x
  rw [fenchelConjugateBilin_apply]
  refine sSup_le ?_
  rintro _ ⟨y, rfl⟩
  change (p x y : EReal) - fenchelConjugateBilin p f y ≤ f x
  have hterm : (p x y : EReal) - f x ≤ fenchelConjugateBilin p f y := by
    rw [fenchelConjugateBilin_apply]
    exact le_sSup ⟨x, rfl⟩
  have hconj := fenchelConjugateBilin_ne_bot_of_proper p f hf y
  have hsum := (EReal.sub_le_iff_le_add (.inl (hf.ne_bot x)) (.inr hconj)).mp hterm
  exact (EReal.sub_le_iff_le_add (.inl hconj) (.inr (hf.ne_bot x))).mpr
    (by rwa [add_comm])

/-- If a proper function's Fenchel conjugate is below top somewhere, its triconjugate
under the successive pairings `p`, `p.flip`, and `p` equals its conjugate. -/
theorem fenchelConjugateBilin_triconjugate_eq_of_proper {F : Type*}
    [AddCommGroup F] [Module ℝ F] (p : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f : E → EReal}
    (hf : IsProperExtendedRealFunction f)
    (hdom : ∃ y : F, fenchelConjugateBilin p f y < ⊤) :
    fenchelConjugateBilin p (fenchelConjugateBilin p.flip (fenchelConjugateBilin p f)) =
      fenchelConjugateBilin p f := by
  have hproper : IsProperExtendedRealFunction (fenchelConjugateBilin p f) :=
    (isProperExtendedRealFunction_iff _).mpr
      ⟨fenchelConjugateBilin_ne_bot_of_proper p f hf, hdom⟩
  apply le_antisymm
  · simpa only [LinearMap.flip_flip] using
      fenchelConjugateBilin_biconjugate_le_of_proper p.flip hproper
  · exact fenchelConjugateBilin_antitone p (fenchelConjugateBilin_biconjugate_le_of_proper p hf)
/-- If `k` avoids bottom and the affine function `x ↦ p x ψ + c` minorizes it, the Fenchel
conjugate under `p` takes a value at most `-c` at `ψ`. -/
theorem fenchelConjugateBilin_le_neg_of_affine_minorant
    {F : Type*} [AddCommGroup F] [Module ℝ F]
    (p : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {k : E → EReal} {ψ : F} {c : ℝ}
    (hk_ne_bot : ∀ x : E, k x ≠ ⊥)
    (hψ : ∀ x : E, (p x ψ : EReal) + (c : EReal) ≤ k x) :
    fenchelConjugateBilin p k ψ ≤ (-(c : EReal)) := by
  classical
  rw [fenchelConjugateBilin_apply]
  refine sSup_le ?_
  rintro _ ⟨x, rfl⟩
  have hle_left : (p x ψ : EReal) ≤ (-(c : EReal)) + k x := by
    -- Add `-c` on the right and simplify in `ℝ`.
    have htmp := add_le_add_right (hψ x) (-(c : EReal))
    have hleft :
        (-(c : EReal)) + ((p x ψ : EReal) + (c : EReal)) = (p x ψ : EReal) := by
      -- All terms are real coercions, so this is `-c + (p x ψ + c) = p x ψ` in `ℝ`.
      calc
        (-(c : EReal)) + ((p x ψ : EReal) + (c : EReal))
            = ((-c : ℝ) : EReal) + ((p x ψ + c : ℝ) : EReal) := by
                simp [EReal.coe_add]
        _ = ((-c + (p x ψ + c) : ℝ) : EReal) := by
                simpa using (EReal.coe_add (-c) (p x ψ + c)).symm
        _ = (p x ψ : EReal) := by
                simp [add_left_comm, add_comm]
    calc
      (p x ψ : EReal) = (-(c : EReal)) + ((p x ψ : EReal) + (c : EReal)) := by
            simpa using hleft.symm
      _ ≤ (-(c : EReal)) + k x := htmp
  -- Rewrite `p x ψ - k x ≤ -c` as `p x ψ ≤ -c + k x`.
  exact
    (EReal.sub_le_iff_le_add (a := (p x ψ : EReal)) (b := k x) (c := (-(c : EReal)))
          (.inl (hk_ne_bot x)) (.inr (by simp))).2
      hle_left

/-- If the conjugate at `ψ` is at most `-c` and the affine value `p y ψ + c` exceeds a
real height at `y`, then the biconjugate at `y` strictly exceeds that height. -/
theorem lt_biconjugateBilin_of_affine_certificate
    {F : Type*} [AddCommGroup F] [Module ℝ F]
    (p : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {k : E → EReal} {y : E} {ψ : F} {c r0 : ℝ}
    (hr0 : (r0 : EReal) < (p y ψ : EReal) + (c : EReal))
    (hconj : fenchelConjugateBilin p k ψ ≤ (-(c : EReal))) :
    (r0 : EReal) < fenchelConjugateBilin p.flip (fenchelConjugateBilin p k) y := by
  let kcl := fenchelConjugateBilin p.flip (fenchelConjugateBilin p k)
  have hsub_le : (p y ψ : EReal) - fenchelConjugateBilin p k ψ ≤ kcl y := by
    -- `kcl y` is a supremum over all dual variables; keep only the term for `ψ`.
    rw [show kcl y = _ from fenchelConjugateBilin_apply p.flip _ y]
    have :
        ((p.flip ψ y : ℝ) : EReal) - fenchelConjugateBilin p k ψ ≤
          sSup (Set.range fun φ : F => ((p.flip φ y : ℝ) : EReal) - fenchelConjugateBilin p k φ) :=
      le_sSup ⟨ψ, rfl⟩
    exact this
  have hc_le : (c : EReal) ≤ -(fenchelConjugateBilin p k ψ) := by
    have : -(-(c : EReal)) ≤ -(fenchelConjugateBilin p k ψ) := (EReal.neg_le_neg_iff).2 hconj
    simpa using this
  have hadd_le : (p y ψ : EReal) + (c : EReal) ≤ (p y ψ : EReal) - fenchelConjugateBilin p k ψ := by
    have := add_le_add_left hc_le (p y ψ : EReal)
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
  exact lt_of_lt_of_le hr0 (hadd_le.trans hsub_le)


/-- If an extended-real-valued function is nonnegative and vanishes at zero, its
Fenchel conjugate under any real bilinear pairing is nonnegative and vanishes at zero. -/
theorem fenchelConjugateBilin_nonneg_and_zero {F : Type*} [AddCommGroup F] [Module ℝ F]
    (p : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f : E → EReal}
    (hf_nonneg : ∀ x, (0 : EReal) ≤ f x) (hf0 : f 0 = 0) :
    (∀ y, (0 : EReal) ≤ fenchelConjugateBilin p f y) ∧ fenchelConjugateBilin p f 0 = 0 := by
  have hnonneg (y : F) : (0 : EReal) ≤ fenchelConjugateBilin p f y := by
    rw [fenchelConjugateBilin_apply]
    -- The term at the primal origin is zero for every dual argument.
    exact le_sSup ⟨0, by simp [hf0]⟩
  refine ⟨hnonneg, le_antisymm ?_ (hnonneg 0)⟩
  refine (fenchelConjugateBilin_le_iff p f 0 0).mpr fun x => ?_
  exact EReal.sub_nonpos.mpr (by simpa using hf_nonneg x)

/-- Fenchel–Young for a real bilinear pairing bounds the pairing value by the sum of the
primal value and the conjugate value whenever the primal value is finite at that point. -/
theorem pairing_le_add_fenchelConjugateBilin {F : Type*} [AddCommGroup F] [Module ℝ F]
    (p : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f : E → EReal} (x : E) (y : F)
    (hfbot : f x ≠ ⊥) (hftop : f x ≠ ⊤) :
    (p x y : EReal) ≤ f x + fenchelConjugateBilin p f y := by
  have hterm : (p x y : EReal) - f x ≤ fenchelConjugateBilin p f y := by
    rw [fenchelConjugateBilin_apply]
    exact le_sSup (Set.mem_range_self x)
  rw [add_comm]
  exact (EReal.sub_le_iff_le_add (.inl hfbot) (.inl hftop)).mp hterm

end
