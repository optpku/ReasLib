module

public import ReasLib.Analysis.Convex.PolarCone.Coordinate
public import ReasLib.Analysis.Convex.IntrinsicInterior.Euclidean
import ReasLib.Analysis.Convex.InfimalConvolution.Indicator
import ReasLib.Analysis.Convex.SupportFunction.Coordinate
import ReasLib.Analysis.Convex.SupportFunction.FiniteConvolution

public section

open scoped BigOperators Matrix Pointwise

namespace PointedCone

/-- If finitely many nonempty convex cones have a common Euclidean relative-interior
point, the negative polar of their intersection equals the Minkowski sum of their
negative polars. -/
theorem negDotProductDual_iInter_eq_sum_of_common_ri {n m : ℕ}
    (K : Fin m → ConvexCone ℝ (Fin n → ℝ))
    (hKne : ∀ i, (K i : Set (Fin n → ℝ)).Nonempty)
    (hri : (⋂ i : Fin m,
      euclideanRelativeInterior n (WithLp.ofLp ⁻¹' (K i : Set (Fin n → ℝ)))).Nonempty) :
    (dual (-dotProductBilin ℝ ℝ) (⋂ i, (K i : Set (Fin n → ℝ))) : Set (Fin n → ℝ)) =
      ∑ i, (dual (-dotProductBilin ℝ ℝ) (K i : Set (Fin n → ℝ)) : Set (Fin n → ℝ)) := by
  let C (i : Fin m) : Set (Fin n → ℝ) := K i
  let D (i : Fin m) : Set (Fin n → ℝ) := dual (-dotProductBilin ℝ ℝ) (C i)
  let Kinter := ⨅ i, K i
  have hKinter : (Kinter : Set (Fin n → ℝ)) = ⋂ i, C i := ConvexCone.coe_iInf K
  have hne : (Kinter : Set (Fin n → ℝ)).Nonempty := by
    obtain ⟨x, hx⟩ := hri
    rw [hKinter]
    refine ⟨x.ofLp, Set.mem_iInter.mpr fun i => ?_⟩
    exact (euclideanRelativeInterior_subset_closure n (WithLp.ofLp ⁻¹' C i)).1
      (Set.mem_iInter.mp hx i)
  have hsupport := (SupportFunction.coordinate_iInter_eq_infConv_of_common_ri
    C (fun i => (K i).convex) hKne hri).1
  have hcomponent : (fun i => SupportFunction.coordinate (C i)) =
      fun i => extendedIndicator (D i) :=
    funext fun i => SupportFunction.coordinate_convexCone_eq_polarIndicator (K i) (hKne i)
  have hinter := SupportFunction.coordinate_convexCone_eq_polarIndicator Kinter hne
  rw [hKinter] at hinter
  apply extendedIndicator_injective
  rw [← hinter, hsupport, hcomponent, infimalConvolutionFamily_extendedIndicator]

end PointedCone
