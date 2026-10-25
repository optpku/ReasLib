import ReasLib.Analysis.Convex.UnitBallBarrier
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_16
import Mathlib.Analysis.InnerProductSpace.PiL2

section

variable {n : ℕ}

/-- Proposition 5.16: the ball-pen function from Example 5.29, represented by
`negative_sqrt_one_sub_norm_sq_extension`, is `1`-strongly convex with respect to the Euclidean
norm in the chapter's source-facing extended-real-valued sense. -/
@[instance] theorem negative_sqrt_one_sub_norm_sq_extension_is_strongly_convex_function :
    is_strongly_convex_function
      (negative_sqrt_one_sub_norm_sq_extension : EuclideanSpace ℝ (Fin n) → EReal) 1 := by
  refine is_strongly_convex_function_iff_strongConvexOn_toReal.mpr ?_
  refine ⟨by norm_num, negative_sqrt_one_sub_norm_sq_extension_ne_bot, ?_⟩
  rw [effective_domain_negative_sqrt_one_sub_norm_sq_extension, strongConvexOn_iff_convex]
  refine (strongConvexOn_iff_convex.mp
    negative_sqrt_one_sub_norm_sq_extension_strongConvexOn_closedBall).congr ?_
  intro x hx
  rw [mem_closedBall_zero_iff] at hx
  simp [negative_sqrt_one_sub_norm_sq_extension_of_norm_le_one hx]

/- Proposition 5.16: membership in the effective domain is membership in the closed unit ball. -/
#check (_root_.mem_effective_domain_negative_sqrt_one_sub_norm_sq_extension :
  ∀ {x : EuclideanSpace ℝ (Fin n)},
    x ∈ effective_domain
      (negative_sqrt_one_sub_norm_sq_extension : EuclideanSpace ℝ (Fin n) → EReal) ↔
      x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)

/- Proposition 5.16: the effective domain is exactly the closed unit ball. -/
#check (_root_.effective_domain_negative_sqrt_one_sub_norm_sq_extension :
  effective_domain
    (negative_sqrt_one_sub_norm_sq_extension : EuclideanSpace ℝ (Fin n) → EReal) =
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)

/- Proposition 5.16: the real-valued restriction is `1`-strongly convex on the closed unit ball. -/
#check (_root_.negative_sqrt_one_sub_norm_sq_extension_strongConvexOn_closedBall :
  StrongConvexOn (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) 1
    (fun x : EuclideanSpace ℝ (Fin n) ↦ -Real.sqrt (1 - ‖x‖ ^ (2 : ℕ))))

end
