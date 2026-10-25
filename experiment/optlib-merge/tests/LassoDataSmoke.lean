import ReasLib
import experiment.«optlib-merge».tests.LassoDataRecovery
noncomputable section
open Set OptlibRecovery.LassoData
variable {m n : ℕ+} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {μ : ℝ}
  {μpos : 0<μ} {Ane0 : A≠0} {x₀ : EuclideanSpace ℝ (Fin n)}

-- The discarded function and step fields are recovered by the inverse law, not assumed rfl.
example (p:LASSO A b μ μpos Ane0 x₀) :
    ((fixedDataEquiv (μpos:=μpos) (Ane0:=Ane0)).symm (fixedDataEquiv p)).f=p.f := congrArg LASSO.f (fixedDataEquiv.left_inv p)
example (p:LASSO A b μ μpos Ane0 x₀) :
    ((fixedDataEquiv (μpos:=μpos) (Ane0:=Ane0)).symm (fixedDataEquiv p)).t=p.t := congrArg LASSO.t (fixedDataEquiv.left_inv p)
-- A normalized orbit is directly a consumer of the already accepted PG rate.
example (q:FixedData A b μ x₀) (k:ℕ+) :
    smoothPart A b (q.x k)+nonsmoothPart μ (q.x k)-smoothPart A b q.xm-nonsmoothPart μ q.xm ≤
      (gramNorm A:ℝ)/(2*k)*‖x₀-q.xm‖^2 := by
  exact LASSO_converge (alg:=(fixedDataEquiv (μpos:=μpos) (Ane0:=Ane0)).symm q) k
-- The positive-index boundary k=1 uses the same source algorithm and coefficient.
example (p:LASSO A b μ μpos Ane0 x₀) :
    p.f (p.x 1)+p.h (p.x 1)-p.f p.xm-p.h p.xm ≤ (p.L:ℝ)/2*‖x₀-p.xm‖^2 := by
  simpa using (LASSO_converge (alg:=p) (1:ℕ+))
-- Explicit p transport, including the first update, needs no typeclass [p].
example (p:LASSO A b μ μpos Ane0 x₀) :
    OptlibRecovery.ProxViews.prox_prop (p.t • p.h)
      (p.x 0-p.t • p.f' (p.x 0)) (p.x 1) := (toPG p).update 0
