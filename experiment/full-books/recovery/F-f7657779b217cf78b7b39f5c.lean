import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Algorithm_8_7
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_f7657779b217cf78b7b39f5c




-- Declarations for this item will be appended below by the statement pipeline.

universe u

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- Algorithm 8.7 is `source-facing` in the convex-feasibility API. The canonical owner for each
projection step is the chapter map `metricProjection`. Since the initialization lies in `S₂` and
every full iteration ends with a projection onto `S₂`, the iterate sequence is most naturally
valued in the subtype `S₂`. -/

/-  Algorithm 8.7: for two nonempty closed convex sets `S₁` and `S₂` and an initial point
`x0 ∈ S₂`, the alternating projection method generates the sequence
`x^{k+1} = P_{S₂}(P_{S₁}(x^k))`. -/

def recovered_0 (S₁ S₂ : Set E)
    (hS₁_nonempty : S₁.Nonempty) (hS₁_closed : IsClosed S₁) (hS₁_convex : Convex ℝ S₁)
    (hS₂_nonempty : S₂.Nonempty) (hS₂_closed : IsClosed S₂) (hS₂_convex : Convex ℝ S₂)
    (x0 : S₂) : ℕ → S₂
  | 0 => x0
  | k + 1 =>
      -- The recursive invariant stays subtype-valued in `S₂`, so each full step ends with the
      -- projection onto `S₂` using completeness derived from closedness.
      let xk :=
        alternating_projection_method S₁ S₂ hS₁_nonempty hS₁_closed hS₁_convex
          hS₂_nonempty hS₂_closed hS₂_convex x0 k
      metricProjection S₂ hS₂_nonempty hS₂_closed hS₂_convex
        (metricProjection S₁ hS₁_nonempty hS₁_closed hS₁_convex (xk : E))


example : @recovered_0 = @_root_.alternating_projection_method := by
  funext E instNorm instInner instComplete S1 S2 hne1 hclosed1 hconvex1 hne2 hclosed2 hconvex2 x0 k
  cases k <;> rfl
#print axioms recovered_0
section

variable (S₁ S₂ : Set E)
variable (hS₁_nonempty : S₁.Nonempty) (hS₁_closed : IsClosed S₁) (hS₁_convex : Convex ℝ S₁)
variable (hS₂_nonempty : S₂.Nonempty) (hS₂_closed : IsClosed S₂) (hS₂_convex : Convex ℝ S₂)
variable (x0 : S₂)

local notation "x[" k "]" =>
  alternating_projection_method S₁ S₂ hS₁_nonempty hS₁_closed hS₁_convex
    hS₂_nonempty hS₂_closed hS₂_convex x0 k

-- Proof sketch: unfold the recursive definition of `alternating_projection_method` at `0`.
/-  The alternating-projection sequence starts at the prescribed initial point in `S₂`. -/

theorem recovered_1 :
    x[0] = x0 := by
  first
  | exact _root_.alternating_projection_method_zero
  | solve | apply _root_.alternating_projection_method_zero <;> assumption

#print axioms recovered_1

theorem recovered_2 (k : ℕ) :
    x[k + 1] =
      metricProjection S₂ hS₂_nonempty hS₂_closed hS₂_convex
        (metricProjection S₁ hS₁_nonempty hS₁_closed hS₁_convex (x[k] : E)) := by
  first
  | exact _root_.alternating_projection_method_succ
  | exact _root_.alternating_projection_method_succ (k := k)
  | solve | apply _root_.alternating_projection_method_succ <;> assumption

#print axioms recovered_2
end

end


end


end Recovery_F_f7657779b217cf78b7b39f5c
