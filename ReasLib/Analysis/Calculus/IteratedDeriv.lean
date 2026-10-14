module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Topology.Order.OrderClosed

/-!
# Iterated derivatives on a closed interval

Within-iterated derivatives and ordinary iterated derivatives agree at interior points of a
closed interval whenever the function is smooth enough on the whole interval.
-/

open Set SignType

/-- If `f : ℝ → ℝ` is `ContDiffOn ℝ (n+1)` on `Set.Icc x0 x` and `x0 < x`, then the `k`-th
iterated derivative of `f` within `Set.Icc x0 x` at an interior point `c ∈ Set.Ioo x0 x` equals
the ordinary `k`-th iterated derivative, for every `k ≤ n+1`. -/
public theorem iteratedDerivWithin_eq_iteratedDeriv_Icc {f : ℝ → ℝ} {x0 x c : ℝ} {k n : ℕ}
    (hx0x : x0 < x) (hc : c ∈ Set.Ioo x0 x)
    (hcont : ContDiffOn ℝ (n + 1) f (Set.Icc x0 x)) (hk : k ≤ n + 1) :
    iteratedDerivWithin k f (Set.Icc x0 x) c = iteratedDeriv k f c := by
  have hcIcc : c ∈ Set.Icc x0 x := Set.Ioo_subset_Icc_self hc
  have hcontWithin : ContDiffWithinAt ℝ (n + 1) f (Set.Icc x0 x) c :=
    hcont.contDiffWithinAt hcIcc
  have hcontAt : ContDiffAt ℝ (n + 1) f c :=
    (contDiffWithinAt_iff_contDiffAt (Icc_mem_nhds hc.1 hc.2)).1 hcontWithin
  exact
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hx0x)
      (hcontAt.of_le (by exact_mod_cast hk)) hcIcc
