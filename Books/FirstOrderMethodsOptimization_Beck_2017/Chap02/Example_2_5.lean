module

public import ReasLib.Analysis.Normed.Convex
public import ReasLib.Analysis.Convex.DistancePotential

universe u

section

variable {E : Type u} [NormedAddCommGroup E]

#check (_root_.euclidean_distance_potential : Set E → E → ℝ)

#check (_root_.euclidean_distance_potential_apply : ∀ (C : Set E) (x : E),
    euclidean_distance_potential C x = (‖x‖ ^ 2 - Metric.infDist x C ^ 2) / 2)

#check (_root_.euclidean_distance_potential_empty :
    euclidean_distance_potential (∅ : Set E) = fun x : E ↦ ‖x‖ ^ 2 / 2)

end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

#check (_root_.affineValue_le_potential : ∀ (C : Set E) (x y : E), y ∈ C →
    inner ℝ y x - (‖y‖ ^ 2) / 2 ≤ euclidean_distance_potential C x)

#check (_root_.half_norm_sq_convexOn_univ :
    ConvexOn ℝ Set.univ (fun x : E ↦ (‖x‖ ^ 2) / 2))

#check (_root_.euclidean_distance_potential_eq_sSup_affine : ∀ (C : Set E), C.Nonempty →
    euclidean_distance_potential C =
      fun x ↦ sSup ((fun y : E ↦ inner ℝ y x - (‖y‖ ^ 2) / 2) '' C))

#check (_root_.euclidean_distance_potential_eq_sSup_affine_apply :
    ∀ (C : Set E), C.Nonempty → ∀ (x : E),
    euclidean_distance_potential C x =
      sSup ((fun y : E ↦ inner ℝ y x - (‖y‖ ^ 2) / 2) '' C))

/- Example 2.5: for any subset of a real inner product space, the distance potential is convex. -/
#check (_root_.euclidean_distance_potential_convex : ∀ (C : Set E),
    ConvexOn ℝ Set.univ (euclidean_distance_potential C))

end
