import ReasLib
noncomputable section
open Set InnerProductSpace

example {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E→ℝ) (s : Set E) (x : E) : IsClosed (subdifferentialWithinAt f s x) :=
  isClosed_subdifferentialWithinAt f s x

example {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E→ℝ) (s : Set E) (x : E) : Convex ℝ (subdifferentialWithinAt f s x) :=
  convex_subdifferentialWithinAt f s x

example {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E→ℝ} {s : Set E} {x : E} (hx:f x=g x) (hfg:EqOn f g s) :
    subdifferentialWithinAt f s x=subdifferentialWithinAt g s x :=
  subdifferentialWithinAt_congr hx hfg

example {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f:E→ℝ} {s:Set E} {x y:E} {p q:StrongDual ℝ E}
    (hp:p∈subdifferentialWithinAt f s x) (hq:q∈subdifferentialWithinAt f s y)
    (hx:x∈s) (hy:y∈s) : 0≤(p-q) (x-y) :=
  subdifferentialWithinAt_monotone hp hq hx hy

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f:E→ℝ} {s:Set E} {x:E} {p:StrongDual ℝ E}
    (hx:x∈interior s) (hf:ConvexOn ℝ s f) (hd:HasFDerivAt f p x) :
    subdifferentialWithinAt f s x={p} :=
  subdifferentialWithinAt_eq_singleton hx hf hd

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f:E→ℝ} {s:Set E} {x:E} (hf:ConvexOn ℝ s f)
    (hc:ContinuousAt f x) (hx:x∈interior s) :
    (innerProductSubdifferentialWithinAt f s x).Nonempty :=
  hf.innerProductSubdifferentialWithinAt_nonempty hc hx

example (f:ℝ→ℝ) : IsClosed (innerProductSubdifferentialWithinAt f ∅ 10) :=
  (isClosed_subdifferentialWithinAt f ∅ 10).preimage (toDualMap ℝ ℝ).continuous

example (f:ℝ→ℝ) : Convex ℝ (innerProductSubdifferentialWithinAt f {0} 10) :=
  (convex_subdifferentialWithinAt f {0} 10).linear_preimage (toDualMap ℝ ℝ).toLinearMap

example : subdifferentialWithinAt (fun _ : ℝ => (0:ℝ)) univ 0 = {0} := by
  apply subdifferentialWithinAt_eq_singleton (by simp) (convexOn_const 0 convex_univ)
  exact hasFDerivAt_const (0:ℝ) (0:ℝ)
