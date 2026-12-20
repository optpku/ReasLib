/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.Sections
public import ReasLib.Analysis.Convex.Bifunction
import ReasLib.Data.EReal.Supremum

/-!
# Composition of bifunctions

`bifunctionCompose G F` composes two fiberwise proper convex bifunctions by taking the
infimum of `F u x + G x y` over the intermediate variable `x`. The corresponding
supremal composition `bifunctionComposeSup` takes the supremum of the same sum for
extended-real-valued bifunctions on finite-dimensional real coordinate spaces.
`bifunctionComposeSupGeneric` allows the input, intermediate, and output types to be arbitrary.

The inverse operation swaps the two arguments and negates the value. The inverse of an
infimal composition is the supremal composition of the inverses in reverse order,
using the fact that extended-real negation exchanges infima and suprema.
-/

@[expose] public section

/-- Let `F` be a fiberwise proper convex bifunction from `ℝ^m` to `ℝ^n`, and let `G` be a
fiberwise proper convex bifunction from `ℝ^n` to `ℝ^p`. The composed bifunction `G ⊙ F` from `ℝ^m` to `ℝ^p`
is defined by

`((G ⊙ F) u) y = inf_{x : ℝ^n} ((F u) x + (G x) y)`.

When `F` and `G` are concave instead of convex, the supremal composition takes `sup` in place of `inf`. -/
noncomputable def bifunctionCompose {m n p : Nat}
    (G : FiberwiseProperConvexBifunction n p) (F : FiberwiseProperConvexBifunction m n) :
    (Fin m → ℝ) → (Fin p → ℝ) → EReal :=
  fun u y ↦ ⨅ x : (Fin n → ℝ), F.toFun u x + G.toFun x y

/-- Supremal composition on arbitrary types takes the supremum over the intermediate variable of
the sum of the two extended-real kernel values. -/
noncomputable def bifunctionComposeSupGeneric
    {U X Y : Type*} (G : X → Y → EReal) (F : U → X → EReal) : U → Y → EReal :=
  fun u y => ⨆ x : X, F u x + G x y

/-- Supremum-based composition of raw bifunctions (the concave analogue of `bifunctionCompose`):
`(G ⊙ₛ F) u y = sup_x (F u x + G x y)`. -/
noncomputable def bifunctionComposeSup {m n p : Nat}
    (G : (Fin n → ℝ) → (Fin p → ℝ) → EReal) (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal) :
    (Fin m → ℝ) → (Fin p → ℝ) → EReal :=
  bifunctionComposeSupGeneric G F

/-- Infimal composition minimizes the sum of the two kernel values over the intermediate
coordinate. -/
theorem bifunctionCompose_apply {m n p : ℕ}
    (G : FiberwiseProperConvexBifunction n p) (F : FiberwiseProperConvexBifunction m n)
    (u : Fin m → ℝ) (y : Fin p → ℝ) :
    bifunctionCompose G F u y = ⨅ x : Fin n → ℝ, F.toFun u x + G.toFun x y :=
  rfl

/-- Supremal composition takes the supremum of the sum of the two kernel values over the
intermediate coordinate. -/
theorem bifunctionComposeSup_apply {m n p : ℕ}
    (G : (Fin n → ℝ) → (Fin p → ℝ) → EReal) (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (u : Fin m → ℝ) (y : Fin p → ℝ) :
    bifunctionComposeSup G F u y = ⨆ x : Fin n → ℝ, F u x + G x y :=
  rfl

/-- Evaluating the supremum composition of the inverse
bifunctions gives the expected pointwise supremum formula. -/
private lemma Bifunction.composeSup_inverse_apply {m n p : Nat}
    (F : FiberwiseProperConvexBifunction m n) (G : FiberwiseProperConvexBifunction n p)
    (y : Fin p → ℝ) (u : Fin m → ℝ) :
    bifunctionComposeSup (bifunctionInverse F.toFun) (bifunctionInverse G.toFun) y u =
      ⨆ x : (Fin n → ℝ), (-G.toFun x y) + (-F.toFun u x) := by
  -- Unfold the reversed-order supremum composition and the inverse pointwise.
  simp [bifunctionComposeSup_apply, bifunctionInverse]

-- Proof sketch: Unfold `bifunctionInverse` and `bifunctionCompose` to see that the left-hand side is
-- `-(inf_x (F u x + G x y))` with arguments swapped. Use that negation on `EReal` is order-reversing,
-- hence sends infima to suprema, to rewrite this as `sup_x (-G x y + -F u x)` and then recognize the
-- right-hand side as `bifunctionComposeSup (bifunctionInverse F) (bifunctionInverse G)` (with the
-- appropriate argument order).
/-- For proper convex bifunctions `F` and `G`, the inverse of their composition
`GF` equals the composition of inverses in reversed order:

`(G ⊙ F)_* = F_* G_*`.

In Lean, `G ⊙ F` is `bifunctionCompose G F`, `F_*` is `bifunctionInverse F.toFun`, and the concave
composition on the right-hand side is `bifunctionComposeSup`. -/
theorem bifunctionInverse_compose_eq_composeSup_inverse {m n p : Nat}
    (F : FiberwiseProperConvexBifunction m n) (G : FiberwiseProperConvexBifunction n p) :
    bifunctionInverse (bifunctionCompose G F) =
      bifunctionComposeSup (bifunctionInverse F.toFun) (bifunctionInverse G.toFun) :=
  by
    funext y
    funext u
    -- First turn the negated infimum on the left into a supremum of negated summands.
    calc
      bifunctionInverse (bifunctionCompose G F) y u
          = -(⨅ x : (Fin n → ℝ), F.toFun u x + G.toFun x y) := by
            rfl
      _ = ⨆ x : (Fin n → ℝ), -(F.toFun u x + G.toFun x y) := by
            simpa using
              (ereal_iSup_neg_eq_neg_iInf
                (fun x : (Fin n → ℝ) ↦ F.toFun u x + G.toFun x y)).symm
      _ = ⨆ x : (Fin n → ℝ), (-G.toFun x y) + (-F.toFun u x) := by
            -- Rewrite each summand using `EReal.neg_add`; properness rules out `⊥`.
            have hterm :
                (fun x : Fin n → ℝ ↦ -(F.toFun u x + G.toFun x y)) =
                  (fun x : Fin n → ℝ ↦ (-G.toFun x y) + (-F.toFun u x)) := by
              funext x
              simpa [sub_eq_add_neg, add_comm] using
                (EReal.neg_add (x := F.toFun u x) (y := G.toFun x y)
                  (Or.inl (F.proper.1 u x)) (Or.inr (G.proper.1 x y)))
            simp [hterm]
      _ = bifunctionComposeSup (bifunctionInverse F.toFun) (bifunctionInverse G.toFun) y u := by
            -- The remaining expression is exactly the reversed-order supremum composition.
            simpa using
              (Bifunction.composeSup_inverse_apply
                (F := F) (G := G) (y := y) (u := u)).symm
