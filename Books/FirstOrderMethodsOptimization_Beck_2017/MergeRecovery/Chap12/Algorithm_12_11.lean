import FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_13
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_10
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_11
import ReasLib.MergeRecovery.PrivateAccess

noncomputable section

section

variable (n : ℕ)

/- Algorithm 12.11 is `source-facing` in the subsection on one-dimensional total variation
denoising.

Domain sampling against the nearby project owners identifies:
- `one_dimensional_total_variation_dpg_primal_point` and
  `one_dimensional_total_variation_dpg_dual_update` from Algorithm 12.10 as the canonical owners
  of the shared step-(a) / step-(b) primitives for one-dimensional TV denoising;
- `fista_momentum_sequence` and `fista_momentum_update` from Algorithm 10.13 as the canonical
  Chapter 10 owners of the scalar recurrence `t_(k+1) = (1 + √(1 + 4 t_k^2)) / 2`.

This separates the API into:
- `source-facing`: the named iterate families `u^k`, `y^k`, and `w^k`;
- `bridge/view`: the recursive iterate state storing the current dual iterate, extrapolated
  iterate, and momentum value needed for the exact FDPG step-(d) update.

The scalar sequence `t_k` itself is already owned upstream by `fista_momentum_sequence`, so this
file reuses that canonical owner directly on theorem surfaces instead of introducing a parallel
public momentum definition carrying the TV problem-data binders. Matching Algorithm 12.10, the
source-facing iterate owners keep the canonical signal-length parameter `n : ℕ` and the positive
regularization parameter `lam : PosReal`. -/


private def source0_one_dimensional_total_variation_fdpg_initial_state
    (y0 : EuclideanSpace ℝ (Fin (n - 1))) : (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_11.0.OneDimensionalTotalVariationFDPGState") n :=
  OneDimensionalTotalVariationFDPGState.ofComponents n y0 y0
    (fista_momentum_sequence 0)

private def source0_one_dimensional_total_variation_fdpg_state_update
    (d : EuclideanSpace ℝ (Fin n)) (lam : PosReal) (k : ℕ)
    (state : (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_11.0.OneDimensionalTotalVariationFDPGState") n) :
    (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_11.0.OneDimensionalTotalVariationFDPGState") n :=
  let u := one_dimensional_total_variation_dpg_primal_point n d ((target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_11.0.OneDimensionalTotalVariationFDPGState.wCur") state)
  let yNext := one_dimensional_total_variation_dpg_dual_update n lam u ((target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_11.0.OneDimensionalTotalVariationFDPGState.wCur") state)
  let tNext := fista_momentum_sequence (k + 1)
  OneDimensionalTotalVariationFDPGState.ofComponents n yNext
    (yNext + ((fista_momentum_sequence k - 1) / tNext) • (yNext - ((target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_11.0.OneDimensionalTotalVariationFDPGState.yCur") state)))
    tNext

private def source0_one_dimensional_total_variation_fdpg_state
    (d : EuclideanSpace ℝ (Fin n)) (lam : PosReal)
    (y0 : EuclideanSpace ℝ (Fin (n - 1))) :
    ℕ → (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_11.0.OneDimensionalTotalVariationFDPGState") n
  | 0 => source0_one_dimensional_total_variation_fdpg_initial_state n y0
  | k + 1 =>
      source0_one_dimensional_total_variation_fdpg_state_update n d lam k
        (source0_one_dimensional_total_variation_fdpg_state d lam y0 k)

/- Algorithm 12.11: for the one-dimensional total variation denoising problem
`min_x { (1 / 2) ‖x - d‖_2^2 + λ ‖D x‖_1 }`, with signal length `n`, positive regularization
parameter `λ` encoded by `lam : PosReal`, and initialization `w⁰ = y⁰ = y0 ∈ ℝ^(n-1)`,
the iterate families below generate the FDPG recursion with
`u^k = Dᵀ w^k + d`,
`y^(k+1) = w^k - (1 / 4) D u^k + (1 / 4) T_[4 λ] (D u^k - 4 w^k)`,
`t_(k+1) = (1 + √(1 + 4 t_k^2)) / 2`,
and
`w^(k+1) = y^(k+1) + ((t_k - 1) / t_(k+1)) (y^(k+1) - y^k)`. -/
section

/- The one-dimensional TV FDPG dual sequence starts from the prescribed initialization
`y⁰ = y0`. -/
end

end
