/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Zhiyan Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import ReasLib.Data.Fin.Rearrangement
public import ReasLib.Analysis.Convex.ProperFunction
public import ReasLib.Analysis.Convex.ExtendedIndicator

/-!
# Absolute symmetry of functions on real coordinate spaces

An extended-real-valued function is absolutely symmetric exactly when it factors
through the continuous map taking coordinatewise absolute values into the
nonnegative orthant.

On a finite coordinate space, absolute permutation symmetry combines properness
with invariance under sorting the absolute values in decreasing order. For a
set with an absolutely permutation symmetric indicator, the sorted absolute values
of every member also belong to the set.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 7.
* R. Tyrrell Rockafellar, *Convex Analysis*, Section 12.
-/

@[expose] public section

namespace Function

section

variable {ι : Type*}

/-- The coordinatewise map from `ι → ℝ` to `ι → ℝ≥0` obtained by taking absolute values. -/
def nnabs (x : ι → ℝ) : ι → NNReal :=
  Real.nnabs ∘ x

/-- An extended-real-valued function on `ι → ℝ` is absolutely symmetric when it depends only on
the coordinatewise absolute values of its input, equivalently when `f x = f (|x|)` for every `x`. -/
def IsAbsolutelySymmetric (f : (ι → ℝ) → EReal) : Prop :=
  ∀ x, f x = f (|x|)

/-- Evaluating the coordinatewise nonnegative absolute-value map gives the scalar absolute value. -/
@[simp] theorem nnabs_apply (x : ι → ℝ) (i : ι) :
    nnabs x i = Real.nnabs (x i) :=
  rfl

/-- Coercing `nnabs x` back to `ι → ℝ` recovers the coordinatewise absolute-value function `|x|`. -/
@[simp] theorem coe_nnabs (x : ι → ℝ) : (fun i ↦ ((nnabs x i : NNReal) : ℝ)) = |x| := by
  funext i
  simp [nnabs, Real.coe_nnabs]

/-- Coercing a nonnegative coordinate family to real values and taking coordinatewise absolute
values recovers the original family. -/
theorem nnabs_coe (y : ι → NNReal) :
    nnabs (fun i => (y i : ℝ)) = y := by
  funext i
  exact Real.nnabs_coe (y i)

/-- Coordinatewise absolute values are invariant under simultaneous negation of all coordinates. -/
theorem nnabs_neg (x : ι → ℝ) : nnabs (-x) = nnabs x := by
  funext i
  apply NNReal.coe_injective
  simp [nnabs, Real.coe_nnabs]

/-- The coordinatewise inclusion of nonnegative real families into real families is continuous. -/
theorem continuous_coe_nnreal :
    Continuous (fun y : ι → NNReal => fun i => (y i : ℝ)) := by
  exact continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)

/-- Taking coordinatewise absolute values is continuous for the product topologies. -/
theorem continuous_nnabs : Continuous (nnabs (ι := ι)) := by
  refine continuous_pi fun i => ?_
  have hcont : Continuous fun x : ι → ℝ => |x i| :=
    continuous_abs.comp (continuous_apply i)
  exact hcont.subtype_mk (fun x => abs_nonneg (x i))

/-- Taking coordinatewise absolute values does not change the image of `nnabs`. -/
@[simp] theorem nnabs_abs (x : ι → ℝ) : nnabs (|x|) = nnabs x := by
  -- Compare the two maps coordinatewise and use `abs_abs` on each coordinate.
  funext i
  simp [nnabs]

-- Proof sketch: if `f` is absolutely symmetric, define `g` on `ι → ℝ≥0` by restricting `f` along
-- the coercion `(ι → NNReal) → (ι → ℝ)`. Conversely, if `f` factors through `nnabs`,
-- then `f x` depends only on `|x|`.
/-- An extended-real-valued function on `ι → ℝ` is absolutely symmetric exactly when it factors
through the coordinatewise absolute-value map into `ι → ℝ≥0`. -/
theorem isAbsolutelySymmetric_iff_exists_factor_through_nnabs (f : (ι → ℝ) → EReal) :
    IsAbsolutelySymmetric f ↔ ∃ g : (ι → NNReal) → EReal, f = g ∘ nnabs := by
  constructor
  · intro hf
    -- Restrict `f` to the nonnegative orthant to obtain the factor.
    refine ⟨fun y ↦ f (fun i ↦ ((y i : NNReal) : ℝ)), ?_⟩
    -- Prove equality of functions by evaluating at an arbitrary `x`.
    funext x
    calc
      f x = f (|x|) := hf x
      _ = f (fun i ↦ ((nnabs x i : NNReal) : ℝ)) := by rw [coe_nnabs]
      _ = (fun y ↦ f (fun i ↦ ((y i : NNReal) : ℝ))) (nnabs x) := rfl
  · rintro ⟨g, rfl⟩ x
    -- After factoring through `nnabs`, invariance is exactly the statement `nnabs (|x|) = nnabs x`.
    simp [Function.comp, nnabs_abs]

end

noncomputable section

variable {n : ℕ}

open scoped Function

/-- A proper extended-real-valued function on `ℝ^n` is absolutely permutation symmetric when it
depends only on the decreasing rearrangement of the absolute coordinate values. -/
class IsAbsolutelyPermutationSymmetric (f : (Fin n → ℝ) → EReal) : Prop
    extends IsProperExtendedRealFunction f where
  map_eq_abs_descendingRearrangement (x : Fin n → ℝ) : f x = f (|x|↓)

/-- An extended-real-valued function on `ℝ^n` is absolutely permutation symmetric exactly when it
never takes the value `-∞`, has nonempty effective domain, and is unchanged by replacing `x` with
the decreasing rearrangement of its absolute coordinate values. -/
theorem isAbsolutelyPermutationSymmetric_iff
    (f : (Fin n → ℝ) → EReal) :
    IsAbsolutelyPermutationSymmetric f ↔
      (∀ x, f x ≠ ⊥) ∧ {x | f x < ⊤}.Nonempty ∧
        ∀ x : Fin n → ℝ, f x = f (|x|↓) := by
  constructor
  · intro hf
    exact ⟨hf.ne_bot, hf.effective_domain_nonempty, hf.map_eq_abs_descendingRearrangement⟩
  · rintro ⟨h_ne_bot, h_nonempty, h_map⟩
    exact
      { ne_bot := h_ne_bot
        effective_domain_nonempty := h_nonempty
        map_eq_abs_descendingRearrangement := h_map }

/-- The constant zero extended-real-valued function on `ℝ^n` is absolutely permutation
symmetric. -/
instance IsAbsolutelyPermutationSymmetric.zero_instance :
    IsAbsolutelyPermutationSymmetric (fun _ : Fin n → ℝ ↦ (0 : EReal)) := by
  refine
    { ne_bot := ?_
      effective_domain_nonempty := ?_
      map_eq_abs_descendingRearrangement := ?_ }
  · intro x
    simp
  · refine ⟨0, ?_⟩
    change (0 : EReal) < ⊤
    simp
  · intro x
    simp

end

/-- If a set's indicator is absolutely permutation symmetric, the decreasing rearrangement
of the coordinatewise absolute values of any member belongs to the set. -/
theorem IsAbsolutelyPermutationSymmetric.descendingAbs_mem {n : ℕ}
    {C : Set (Fin n → ℝ)}
    (hC : IsAbsolutelyPermutationSymmetric (extendedIndicator C))
    {z : Fin n → ℝ} (hz : z ∈ C) :
    descendingRearrangement (fun i ↦ |z i|) ∈ C := by
  have h : extendedIndicator C z =
      extendedIndicator C (descendingRearrangement (fun i ↦ |z i|)) :=
    hC.map_eq_abs_descendingRearrangement z
  by_contra hdesc
  rw [extendedIndicator_of_mem hz, extendedIndicator_of_not_mem hdesc] at h
  exact EReal.zero_ne_top h

end Function

end
