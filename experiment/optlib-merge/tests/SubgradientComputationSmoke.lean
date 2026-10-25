import ReasLib
noncomputable section
open Set InnerProductSpace
open scoped Pointwise

example {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f:E→ℝ} {s:Set E} {x:E} {c:ℝ} (hc:0<c) :
    subdifferentialWithinAt (c • f) s x=c • subdifferentialWithinAt f s x :=
  subdifferentialWithinAt_pos_smul hc

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f:E→ℝ} {x:E} (p:Module.Dual ℝ E) (hc:ContinuousAt f x)
    (hp:∀y, f x+p (y-x)≤f y) : Continuous p :=
  p.continuous_of_support_at_continuousAt hc hp

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g:E→ℝ} {x:E} (hf:ConvexOn ℝ univ f) (hg:ConvexOn ℝ univ g)
    (hc:ContinuousAt f x) : subdifferentialAt (f+g) x=subdifferentialAt f x+subdifferentialAt g x :=
  subdifferentialAt_add_eq_of_continuousAt hf hg hc

example : innerProductSubdifferentialAt abs 0=Icc (-1) 1 := by
  simpa using innerProductSubdifferentialAt_abs 0

example : innerProductSubdifferentialAt abs 2={1} := by
  simpa [Real.sign_of_pos (by norm_num : (0:ℝ)<2)] using innerProductSubdifferentialAt_abs 2

example : innerProductSubdifferentialAt abs (-2)={-1} := by
  simpa [Real.sign_of_neg (by norm_num : (-2:ℝ)<0)] using innerProductSubdifferentialAt_abs (-2)

example (f:ℝ→ℝ) : subdifferentialWithinAt ((2:ℝ) • f) ∅ 5=
    (2:ℝ) • subdifferentialWithinAt f ∅ 5 :=
  subdifferentialWithinAt_pos_smul (by norm_num)

example (f:ℝ→ℝ) : subdifferentialWithinAt ((3:ℝ) • f) {0} 5=
    (3:ℝ) • subdifferentialWithinAt f {0} 5 :=
  subdifferentialWithinAt_pos_smul (by norm_num)

example : innerProductSubdifferentialAt abs 0≠{0} := by
  rw [innerProductSubdifferentialAt_abs]
  norm_num

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g:E→ℝ} {x:E} (hf:ConvexOn ℝ univ f) (hg:ConvexOn ℝ univ g)
    (hc:ContinuousAt f x) {p q:StrongDual ℝ E}
    (hp:p∈subdifferentialAt f x) (hq:q∈subdifferentialAt g x) :
    p+q∈subdifferentialAt (f+g) x := by
  rw [subdifferentialAt_add_eq_of_continuousAt hf hg hc]
  exact Set.mem_add.mpr ⟨p,hp,q,hq,rfl⟩
