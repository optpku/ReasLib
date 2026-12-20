/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate

/-!
# Fenchel dual objectives

Splitting the primal sum `f x + g x` introduces the equality constraint
`x = z`. For proper extended-real functions, taking the infimum of the split
Lagrangian gives the Fenchel dual objective `-f*(y) - g*(-y)`. Its supremum over
the algebraic dual space is the dual problem value. The module also defines a
dual objective for a composite primal function and proves that every dual
evaluation bounds every primal evaluation from below.
-/

@[expose] public section

noncomputable section

universe u v

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- The Lagrangian of the split equality-constrained formulation
`min_{x,z} {f x + g z : x = z}` with dual variable `y ∈ E*`. -/
def fenchel_split_lagrangian
    (f g : E → EReal) (x z : E) (y : Module.Dual ℝ E) : EReal :=
  f x + g z + (y (z - x) : EReal)

/-- Evaluating the split Lagrangian gives the split objective plus the dual pairing of the equality
constraint residual `z - x`. -/
@[simp] theorem fenchel_split_lagrangian_apply
    (f g : E → EReal) (x z : E) (y : Module.Dual ℝ E) :
    fenchel_split_lagrangian f g x z y = f x + g z + (y (z - x) : EReal) := rfl

/-- The split Lagrangian rewrites as the negative of the two affine-conjugate integrands. -/
theorem fenchel_split_lagrangian_eq_neg_conjugate_integrands
    (f g : E → EReal) (x z : E) (y : Module.Dual ℝ E) :
    fenchel_split_lagrangian f g x z y =
      -((y x : EReal) - f x) - (((-y) z : EReal) - g z) := by
  have hx : -((y x : EReal) - f x) = f x - (y x : EReal) := by
    rw [EReal.neg_sub] <;> simp [sub_eq_add_neg, add_comm]
  have hz : -((((-y) z : EReal) - g z)) = g z - (((-y) z : EReal)) := by
    rw [EReal.neg_sub] <;> simp [sub_eq_add_neg, add_comm]
  have hy : (y (z - x) : EReal) = ((y z - y x : ℝ) : EReal) := by
    simp [map_sub]
  calc
    fenchel_split_lagrangian f g x z y = f x + g z + (y (z - x) : EReal) := by
      rw [fenchel_split_lagrangian_apply]
    _ = f x + g z + ((y z - y x : ℝ) : EReal) := by
      rw [hy]
    _ = f x - (y x : EReal) + (g z - (((-y) z : EReal))) := by
      simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    _ = -((y x : EReal) - f x) - (((-y) z : EReal) - g z) := by
      rw [← hx, ← hz, ← sub_eq_add_neg]

/-- Fenchel's dual objective for the primal problem `min_x (f x + g x)`, equivalently
for the split problem `min_{x,z} {f x + g z : x = z}`, is
`q(y) = -f*(y) - g*(-y)`, using `conjugate_function` for the two conjugates. -/
def fenchel_dual_objective (f g : E → EReal) : Module.Dual ℝ E → EReal :=
  fun y ↦ -conjugate_function f y - conjugate_function g (-y)

/-- Evaluating Fenchel's dual objective at `y` gives `-f*(y) - g*(-y)`. -/
@[simp] theorem fenchel_dual_objective_apply (f g : E → EReal) (y : Module.Dual ℝ E) :
    fenchel_dual_objective f g y = -conjugate_function f y - conjugate_function g (-y) := rfl

/-- For proper extended-real-valued functions, the split Lagrangian range is the negated
range of the separable sum of the two affine-conjugate integrands. -/
lemma fenchel_split_lagrangian_range_eq_neg_integrand_range
    (f g : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hg_proper : IsProperExtendedRealFunction g) (y : Module.Dual ℝ E) :
    Set.range (fun xz : E × E ↦ fenchel_split_lagrangian f g xz.1 xz.2 y) =
      -Set.range
        (fun xz : E × E ↦ ((y xz.1 : EReal) - f xz.1) + (((-y) xz.2 : EReal) - g xz.2)) := by
  ext w
  constructor
  · rintro ⟨⟨x, z⟩, rfl⟩
    rw [Set.mem_neg]
    refine ⟨(x, z), ?_⟩
    have hx_ne_top : ((y x : EReal) - f x) ≠ ⊤ :=
      affinePairingMinusValue_ne_top_of_proper f hf_proper y x
    have hz_ne_top : (((-y) z : EReal) - g z) ≠ ⊤ :=
      affinePairingMinusValue_ne_top_of_proper g hg_proper (-y) z
    have hsplit :
        fenchel_split_lagrangian f g x z y =
          -(((y x : EReal) - f x) + (((-y) z : EReal) - g z)) := by
      -- Combine the two negated affine pieces into one negated sum.
      rw [fenchel_split_lagrangian_eq_neg_conjugate_integrands]
      rw [(EReal.neg_add (.inr hz_ne_top) (.inl hx_ne_top)).symm]
    calc
      ((y x : EReal) - f x) + (((-y) z : EReal) - g z)
          = -(-(((y x : EReal) - f x) + (((-y) z : EReal) - g z))) := by
              simp
      _ = -fenchel_split_lagrangian f g x z y := by
              rw [hsplit]
  · rw [Set.mem_neg]
    rintro ⟨⟨x, z⟩, hw⟩
    refine ⟨(x, z), ?_⟩
    have hx_ne_top : ((y x : EReal) - f x) ≠ ⊤ :=
      affinePairingMinusValue_ne_top_of_proper f hf_proper y x
    have hz_ne_top : (((-y) z : EReal) - g z) ≠ ⊤ :=
      affinePairingMinusValue_ne_top_of_proper g hg_proper (-y) z
    have hsplit :
        fenchel_split_lagrangian f g x z y =
          -(((y x : EReal) - f x) + (((-y) z : EReal) - g z)) := by
      -- Reuse the same normalization in the reverse membership direction.
      rw [fenchel_split_lagrangian_eq_neg_conjugate_integrands]
      rw [(EReal.neg_add (.inr hz_ne_top) (.inl hx_ne_top)).symm]
    have hw' : w = fenchel_split_lagrangian f g x z y := by
      -- Negating the witness identity recovers the original Lagrangian value.
      calc
        w = -(-w) := by simp
        _ = -(((y x : EReal) - f x) + (((-y) z : EReal) - g z)) := by rw [← hw]
        _ = fenchel_split_lagrangian f g x z y := by rw [hsplit]
    exact hw'.symm

/-- For proper extended-real-valued functions, the Fenchel dual objective is the infimum
`q(y) = inf_{x,z} L(x, z; y)` of the split Lagrangian. -/
theorem fenchel_dual_objective_eq_sInf_split_lagrangian
    (f g : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hg_proper : IsProperExtendedRealFunction g) (y : Module.Dual ℝ E) :
    fenchel_dual_objective f g y =
      sInf (Set.range fun xz : E × E ↦ fenchel_split_lagrangian f g xz.1 xz.2 y) := by
  let ψ : E × E → EReal :=
    fun xz ↦ ((y xz.1 : EReal) - f xz.1) + (((-y) xz.2 : EReal) - g xz.2)
  have hrange :
      Set.range (fun xz : E × E ↦ fenchel_split_lagrangian f g xz.1 xz.2 y) = -Set.range ψ := by
    -- Normalize the Lagrangian range once so the main proof can stay at the order-theoretic API.
    simpa [ψ] using fenchel_split_lagrangian_range_eq_neg_integrand_range f g hf_proper hg_proper y
  have hf_conj_ne_bot : conjugate_function f y ≠ ⊥ :=
    conjugate_function_ne_bot_of_proper f hf_proper y
  have hg_conj_ne_bot : conjugate_function g (-y) ≠ ⊥ :=
    conjugate_function_ne_bot_of_proper g hg_proper (-y)
  -- Rewrite the split infimum as the negation of a separable supremum problem.
  calc
    fenchel_dual_objective f g y
        = -(conjugate_function f y + conjugate_function g (-y)) := by
            rw [fenchel_dual_objective_apply]
            rw [(EReal.neg_add (.inl hf_conj_ne_bot) (.inr hg_conj_ne_bot)).symm]
    _ = -(sSup (Set.range fun x : E ↦ (y x : EReal) - f x) +
          sSup (Set.range fun z : E ↦ (((-y) z : EReal) - g z))) := by
            rw [conjugate_function_apply, conjugate_function_apply]
    _ = -((⨆ x : E, (y x : EReal) - f x) + ⨆ z : E, (((-y) z : EReal) - g z)) := by
            rw [sSup_range, sSup_range]
    _ = -(⨆ xz : E × E, ψ xz) := by
            rw [EReal.iSup_add_eq_iSup_prod]
    _ = -sSup (Set.range ψ) := by
            rw [← sSup_range]
    _ = sInf (-Set.range ψ) := by
            simpa using (ereal_sInf_neg (Set.range ψ)).symm
    _ = sInf (Set.range fun xz : E × E ↦ fenchel_split_lagrangian f g xz.1 xz.2 y) := by
            rw [← hrange]

/-- The value of Fenchel's dual problem `(D)` is the supremum of the dual objective over the dual
space `E*`. -/
def fenchel_dual_problem_value (f g : E → EReal) : EReal :=
  sSup (Set.range (fenchel_dual_objective f g))

/-- The dual problem value is the `EReal` supremum of the range of `fenchel_dual_objective`. -/
@[simp] theorem fenchel_dual_problem_value_eq_sSup (f g : E → EReal) :
    fenchel_dual_problem_value f g = sSup (Set.range (fenchel_dual_objective f g)) := rfl

section Composite

variable {X : Type u} {Y : Type v} [AddCommMonoid Y] [Module ℝ Y]

/-- The Fenchel dual objective for the composite primal objective `barF x + phi (u x)` is
the infimum of `barF x + y (u x)` over all primal points, minus the conjugate of `phi` at `y`. -/
def fenchel_composite_dual_objective
    (barF : X → EReal) (phi : Y → EReal) (u : X → Y) (y : Module.Dual ℝ Y) : EReal :=
  sInf (Set.range fun x ↦ barF x + (y (u x) : EReal)) - conjugate_function phi y

/-- Evaluating the composite Fenchel dual objective gives the infimum of the primal component
plus the dual pairing, minus the conjugate of the outer function. -/
theorem fenchel_composite_dual_objective_apply
    (barF : X → EReal) (phi : Y → EReal) (u : X → Y) (y : Module.Dual ℝ Y) :
    fenchel_composite_dual_objective barF phi u y =
      sInf (Set.range fun x ↦ barF x + (y (u x) : EReal)) - conjugate_function phi y := rfl

/-- The composite Fenchel dual objective at any algebraic dual functional is bounded above by
the composite primal objective at every primal point. -/
theorem fenchel_composite_dual_objective_le_primal
    (barF : X → EReal) (phi : Y → EReal) (u : X → Y) (y : Module.Dual ℝ Y) (x : X) :
    fenchel_composite_dual_objective barF phi u y ≤ barF x + phi (u x) := by
  have hinf : sInf (Set.range fun z ↦ barF z + (y (u z) : EReal)) ≤
      barF x + (y (u x) : EReal) := sInf_le (Set.mem_range_self x)
  have hsample := sub_le_conjugate_function phi y (u x)
  calc
    fenchel_composite_dual_objective barF phi u y
        ≤ (barF x + (y (u x) : EReal)) - ((y (u x) : EReal) - phi (u x)) :=
      EReal.sub_le_sub hinf hsample
    _ = barF x + (y (u x) : EReal) + (-(y (u x) : EReal) + phi (u x)) := by
      rw [sub_eq_add_neg, EReal.neg_sub (Or.inl (EReal.coe_ne_bot _))
        (Or.inl (EReal.coe_ne_top _))]
    _ = (barF x + phi (u x)) + (y (u x) : EReal) - (y (u x) : EReal) := by
      rw [sub_eq_add_neg]
      ac_rfl
    _ = barF x + phi (u x) := EReal.add_sub_cancel_right

end Composite
