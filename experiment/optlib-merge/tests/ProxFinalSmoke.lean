import ReasLib
import experiment.«optlib-merge».tests.ProxFinalRecovery
noncomputable section
open Set InnerProductSpace
open OptlibRecovery.ProxViews

example {E:Type*} [NormedAddCommGroup E] [ProperSpace E] {f:E→ℝ}
    (hf:LowerSemicontinuous f) (hb:BddBelow (range f)) (x:E) :
    (prox[f.toEReal] x).Nonempty ∧ IsCompact (prox[f.toEReal] x) :=
  prox_toEReal_nonempty_isCompact_of_lowerSemicontinuous_bddBelow hf hb x

example {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f:E→ℝ} {x u:E} (hf:ConvexOn ℝ univ f) :
    u∈prox[f.toEReal] x ↔ toDualMap ℝ E (x-u)∈subdifferentialAt f u :=
  mem_prox_toEReal_iff_dual_subgradient hf

example {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f:E→ℝ} {x u:E} {p:StrongDual ℝ E} (hf:ConvexOn ℝ univ f) (hd:HasFDerivAt f p u) :
    u∈prox[f.toEReal] x ↔ p=toDualMap ℝ E (x-u) :=
  mem_prox_toEReal_iff_fderiv_eq hf hd

example {E:Type*} [NormedAddCommGroup E] (f:E→ℝ) (x:E) (h:∃y,prox_set f x y) :
    OptlibRecovery.ProxFinal.prox_point f x h∈prox[f.toEReal] x :=
  OptlibRecovery.ProxFinal.prox_point_mem_prox f x h

example {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [ProperSpace E]
    (f:E→ℝ) (x:E) (hf:LowerSemicontinuous f) (hb:BddBelow (f '' univ)) :
    OptlibRecovery.ProxFinal.prox_point_c f x hf hb∈prox[f.toEReal] x :=
  OptlibRecovery.ProxFinal.prox_point_c_mem_prox f x hf hb

example {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [ProperSpace E]
    (f:E→ℝ) (x:E) (hc:ContinuousOn f univ) (hf:ConvexOn ℝ univ f) :
    OptlibRecovery.ProxFinal.prox_point_c' f x hc hf∈prox[f.toEReal] x :=
  OptlibRecovery.ProxFinal.prox_point_c'_mem_prox f x hc hf

example {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f:E→ℝ) {f':E→E} (x u:E) (hf:ConvexOn ℝ univ f)
    (hd:∀u,HasGradientAt f (f' u) u) : prox_prop ((0:ℝ) • f) x u ↔ (0:E)=x-u := by
  simpa only [zero_smul] using
    (OptlibRecovery.ProxFinal.prox_iff_grad_smul (x:=x) f 0 hf hd le_rfl u)

example {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f:E→ℝ) (x u:E) {t:ℝ} (hf:ConvexOn ℝ univ f) (ht:0<t) :
    prox_prop (t • f) x u ↔ (1/t) • (x-u)∈OptlibRecovery.SubgradientView.SubderivAt f u :=
  OptlibRecovery.ProxFinal.prox_iff_subderiv_smul (x:=x) f hf ht u

example (x:ℝ) : (prox[(fun u:ℝ=>-min ‖u‖ 1).toEReal] x).Nonempty := by
  apply (prox_toEReal_nonempty_isCompact_of_lowerSemicontinuous_bddBelow
    (f:=fun u:ℝ=>-min ‖u‖ 1) ?_ ?_ x).1
  · exact (continuous_norm.min continuous_const).neg.lowerSemicontinuous
  · refine ⟨-1,?_⟩
    rintro y ⟨u,rfl⟩
    exact neg_le_neg (min_le_right _ _)

example {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x u:E) :
    u∈prox[(fun _:E=>(0:ℝ)).toEReal] x ↔ (0:StrongDual ℝ E)=toDualMap ℝ E (x-u) :=
  mem_prox_toEReal_iff_fderiv_eq (convexOn_const 0 convex_univ) (hasFDerivAt_const 0 u)

example {E:Type*} [NormedAddCommGroup E] [ProperSpace E] {f:E→ℝ}
    (hf:LowerSemicontinuous f) (hb:BddBelow (range f)) (x:E) :
    IsCompact (prox[f.toEReal] x) :=
  (prox_toEReal_nonempty_isCompact_of_lowerSemicontinuous_bddBelow hf hb x).2

example {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f:E→ℝ) (x u:E) (hf:ConvexOn ℝ univ f) :
    prox_prop f x u ↔ x-u∈OptlibRecovery.SubgradientView.SubderivAt f u :=
  OptlibRecovery.ProxFinal.prox_iff_subderiv (x:=x) f hf u
