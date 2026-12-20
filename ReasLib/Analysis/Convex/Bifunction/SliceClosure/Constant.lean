/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.SliceClosure

/-!
# Partial closures of constant saddle functions

The first-coordinate concave closure and the second-coordinate convex closure
both fix every constant extended-real kernel, including the infinite constants.
A finite constant kernel is concave-convex on any constraint product and is
upper closed on the full product.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 34.
-/

@[expose] public section

namespace Bifunction

variable {m n : ℕ}

/-- A constant kernel is fixed by the first partial closure. -/
lemma concaveClosureInFirst_const
    (c : EReal) :
    concaveClosureInFirst (fun (_ : Fin m → ℝ) (_ : Fin n → ℝ) => c) =
      (fun (_ : Fin m → ℝ) (_ : Fin n → ℝ) => c) := by
  funext u v
  apply le_antisymm
  · -- Evaluate the outer infimum at radius `1`; the inner supremum of a constant section is
    -- still the same constant.
    have hε : (0 : ℝ) < 1 := by
      norm_num
    calc
      concaveClosureInFirst (fun _ _ => c) u v
          ≤ ⨆ (w : {w : Fin m → ℝ // ‖w - u‖ < (1 : ℝ)}), c :=
            iInf_le
              (fun ε : {ε : ℝ // 0 < ε} =>
                ⨆ (w : {w : Fin m → ℝ // ‖w - u‖ < ε.1}), c)
              ⟨1, hε⟩
      _ = c := by
          apply le_antisymm
          · refine iSup_le ?_
            intro w
            exact le_rfl
          · exact
              le_iSup (fun w : {w : Fin m → ℝ // ‖w - u‖ < (1 : ℝ)} => c)
                ⟨u, by simpa using hε⟩
  · -- Conversely, every inner supremum contains the center point `u`, so the infimum stays
    -- above the constant value.
    refine le_iInf ?_
    intro ε
    refine le_iSup (fun w : {w : Fin m → ℝ // ‖w - u‖ < ε.1} => c)
      ⟨u, ?_⟩
    simpa using ε.2

/-- A constant kernel is fixed by the second partial closure. -/
lemma convexClosureInSecond_const
    (c : EReal) :
    convexClosureInSecond (fun (_ : Fin m → ℝ) (_ : Fin n → ℝ) => c) =
      (fun (_ : Fin m → ℝ) (_ : Fin n → ℝ) => c) := by
  funext u v
  apply le_antisymm
  · -- Each inner infimum is bounded above by the center point `v`.
    refine iSup_le ?_
    intro ε
    refine iInf_le (fun w : {w : Fin n → ℝ // ‖w - v‖ < ε.1} => c)
      ⟨v, ?_⟩
    simpa using ε.2
  · -- Evaluating the outer supremum at radius `1` gives back the same constant value.
    have hε : (0 : ℝ) < 1 := by
      norm_num
    calc
      c
          ≤ ⨅ (w : {w : Fin n → ℝ // ‖w - v‖ < (1 : ℝ)}), c := by
            simp
      _ ≤ convexClosureInSecond (fun _ _ => c) u v := by
            exact
              le_iSup
                (fun ε : {ε : ℝ // 0 < ε} =>
                  ⨅ (w : {w : Fin n → ℝ // ‖w - v‖ < ε.1}), c)
                ⟨1, hε⟩

/-- A finite constant kernel is concave-convex. -/
lemma isConcaveConvexOn_const
    {U X : Type*} [AddCommMonoid U] [Module ℝ U] [AddCommMonoid X] [Module ℝ X]
    (C : Set U) (D : Set X) (c : ℝ) :
    IsConcaveConvexOn C D
      (fun (_ : U) (_ : X) => ((c : ℝ) : EReal)) := by
  unfold IsConcaveConvexOn ERealFunction.IsJensenConcaveOn ERealFunction.IsJensenConvexOn
  constructor
  · intro v hv x y hx hy a b ha hb hab hxy
    change ((a : EReal) * ((c : ℝ) : EReal) + (b : EReal) * ((c : ℝ) : EReal)) ≤
      ((c : ℝ) : EReal)
    -- Rewrite the weighted endpoint sum back to the constant value `c`.
    have hmulA :
        (a : EReal) * ((c : ℝ) : EReal) = ((a * c : ℝ) : EReal) := by
      simpa using (EReal.coe_mul a c).symm
    have hmulB :
        (b : EReal) * ((c : ℝ) : EReal) = ((b * c : ℝ) : EReal) := by
      simpa using (EReal.coe_mul b c).symm
    rw [hmulA, hmulB]
    have hadd :
        ((a * c : ℝ) : EReal) + ((b * c : ℝ) : EReal) =
          (((a * c) + (b * c) : ℝ) : EReal) := by
      simpa using (EReal.coe_add (a * c) (b * c)).symm
    rw [hadd]
    have hConst : a * c + b * c = c := by
      calc
        a * c + b * c = (a + b) * c := by ring
        _ = c := by rw [hab, one_mul]
    rw [hConst]
  · intro u hu x y hx hy a b ha hb hab hxy
    change ((c : ℝ) : EReal) ≤
      ((a : EReal) * ((c : ℝ) : EReal) + (b : EReal) * ((c : ℝ) : EReal))
    -- The same rewrite proves the convex inequality in the second variable.
    have hmulA :
        (a : EReal) * ((c : ℝ) : EReal) = ((a * c : ℝ) : EReal) := by
      simpa using (EReal.coe_mul a c).symm
    have hmulB :
        (b : EReal) * ((c : ℝ) : EReal) = ((b * c : ℝ) : EReal) := by
      simpa using (EReal.coe_mul b c).symm
    rw [hmulA, hmulB]
    have hadd :
        ((a * c : ℝ) : EReal) + ((b * c : ℝ) : EReal) =
          (((a * c) + (b * c) : ℝ) : EReal) := by
      simpa using (EReal.coe_add (a * c) (b * c)).symm
    rw [hadd]
    have hConst : a * c + b * c = c := by
      calc
        a * c + b * c = (a + b) * c := by ring
        _ = c := by rw [hab, one_mul]
    rw [hConst]

/-- A finite constant kernel is upper closed as a saddle function. -/
lemma upperClosed_const
    (c : ℝ) :
    IsUpperClosedSaddleFunction
      (fun (_ : Fin m → ℝ) (_ : Fin n → ℝ) => ((c : ℝ) : EReal)) := by
  have hOrient :
      IsConcaveConvexOn Set.univ Set.univ
        (fun (_ : Fin m → ℝ) (_ : Fin n → ℝ) => ((c : ℝ) : EReal)) :=
    isConcaveConvexOn_const Set.univ Set.univ c
  have hFirstFixed :
      concaveClosureInFirst (fun (_ : Fin m → ℝ) (_ : Fin n → ℝ) => ((c : ℝ) : EReal)) =
        (fun (_ : Fin m → ℝ) (_ : Fin n → ℝ) => ((c : ℝ) : EReal)) :=
    concaveClosureInFirst_const (m := m) (n := n) c
  have hSecondFixed :
      convexClosureInSecond (fun (_ : Fin m → ℝ) (_ : Fin n → ℝ) => ((c : ℝ) : EReal)) =
        (fun (_ : Fin m → ℝ) (_ : Fin n → ℝ) => ((c : ℝ) : EReal)) :=
    convexClosureInSecond_const (m := m) (n := n) c
  left
  constructor
  · -- The orientation is the constant-kernel concave-convexity proved just above.
    exact hOrient
  · -- Because both one-variable closures fix the constant kernel, so does their composition.
    calc
      concaveClosureInFirst (convexClosureInSecond (fun (_ : Fin m → ℝ) (_ : Fin n → ℝ) => ((c : ℝ) : EReal)))
          = concaveClosureInFirst (fun (_ : Fin m → ℝ) (_ : Fin n → ℝ) => ((c : ℝ) : EReal)) := by
            rw [hSecondFixed]
      _ = (fun (_ : Fin m → ℝ) (_ : Fin n → ℝ) => ((c : ℝ) : EReal)) := hFirstFixed

end Bifunction
