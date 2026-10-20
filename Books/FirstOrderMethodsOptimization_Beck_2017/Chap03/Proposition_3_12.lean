module

public import ReasLib.Analysis.InnerProductSpace.SquaredDistance

@[expose] public section

universe u

open Metric

syntax:max "Pp[" term ", " term ", " term ", " term "]" : term

macro_rules
  | `(Pp[$C, $hC_nonempty, $hC_closed, $hC_convex]) =>
      `(projectionPoint $C $hC_nonempty $hC_closed $hC_convex)

#check (metricProjection :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (C : Set E) (hC_nonempty : C.Nonempty)
    (hC_closed : IsClosed C) (hC_convex : Convex ℝ C),
   E → C)

#check (metricProjectionOfComplete :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : Set E) (hC_nonempty : C.Nonempty)
    (hC_complete : IsComplete C) (hC_convex : Convex ℝ C),
   E → C)

#check (projectionPoint :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (C : Set E) (hC_nonempty : C.Nonempty)
    (hC_closed : IsClosed C) (hC_convex : Convex ℝ C),
   E → E)

#check (norm_sub_metricProjectionOfComplete_eq_iInf :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : Set E) (hC_nonempty : C.Nonempty)
    (hC_complete : IsComplete C) (hC_convex : Convex ℝ C) (x : E),
   ‖x - ((metricProjectionOfComplete C hC_nonempty hC_complete hC_convex) x : E)‖ = ⨅ w : C, ‖x - w‖)

#check (inner_sub_metricProjectionOfComplete_le_zero :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : Set E) (hC_nonempty : C.Nonempty)
    (hC_complete : IsComplete C) (hC_convex : Convex ℝ C) (x w : E) (hw : w ∈ C),
   inner ℝ (x - ((metricProjectionOfComplete C hC_nonempty hC_complete hC_convex) x : E)) (w - ((metricProjectionOfComplete C hC_nonempty hC_complete hC_convex) x : E)) ≤ 0)

#check (infDist_eq_dist_metricProjectionOfComplete :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : Set E) (hC_nonempty : C.Nonempty)
    (hC_complete : IsComplete C) (hC_convex : Convex ℝ C) (x : E),
   infDist x C = dist x ((metricProjectionOfComplete C hC_nonempty hC_complete hC_convex) x))

#check (metricProjection_eq_metricProjectionOfComplete :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : Set E) (hC_nonempty : C.Nonempty)
    (hC_complete : IsComplete C) (hC_convex : Convex ℝ C) [CompleteSpace E]
    (hC_closed : IsClosed C) (x : E),
   metricProjection C hC_nonempty hC_closed hC_convex x =
      metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x)

#check (projectionPoint_eq_metricProjectionOfComplete :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : Set E) (hC_nonempty : C.Nonempty)
    (hC_complete : IsComplete C) (hC_convex : Convex ℝ C) [CompleteSpace E]
    (hC_closed : IsClosed C) (x : E),
   (projectionPoint C hC_nonempty hC_closed hC_convex) x =
      (metricProjectionOfComplete C hC_nonempty hC_complete hC_convex x : E))

#check (norm_sub_metricProjection_eq_iInf :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (C : Set E) (hC_nonempty : C.Nonempty)
    (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) (x : E),
   ‖x - (projectionPoint C hC_nonempty hC_closed hC_convex) x‖ = ⨅ w : C, ‖x - w‖)

#check (inner_sub_metricProjection_le_zero :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (C : Set E) (hC_nonempty : C.Nonempty)
    (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) (x w : E) (hw : w ∈ C),
   inner ℝ (x - (projectionPoint C hC_nonempty hC_closed hC_convex) x) (w - (projectionPoint C hC_nonempty hC_closed hC_convex) x) ≤ 0)

#check (infDist_eq_dist_metricProjection :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (C : Set E) (hC_nonempty : C.Nonempty)
    (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) (x : E),
   infDist x C = dist x ((projectionPoint C hC_nonempty hC_closed hC_convex) x))

#check (halfSqInfDistRemainderBound :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (C : Set E) (hC_nonempty : C.Nonempty)
    (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) [FiniteDimensional ℝ E] (x h : E),
   let p := (projectionPoint C hC_nonempty hC_closed hC_convex) x
    let r := (infDist (x + h) C) ^ (2 : ℕ) / 2 - (infDist x C) ^ (2 : ℕ) / 2 -
      inner ℝ (x - p) h
    0 ≤ r ∧ r ≤ ‖h‖ ^ (2 : ℕ) / 2)

/- Proposition 3.12: In a Euclidean space, half the squared distance to a nonempty closed
convex set has gradient equal to the point minus its projection. -/
#check (hasGradientAt_half_sq_infDist :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (C : Set E) (hC_nonempty : C.Nonempty)
    (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) [FiniteDimensional ℝ E] (x : E),
   HasGradientAt (fun y ↦ (infDist y C) ^ 2 / 2) (x - (projectionPoint C hC_nonempty hC_closed hC_convex) x) x)

#check (gradient_half_sq_infDist_eq_sub_metricProjection :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (C : Set E) (hC_nonempty : C.Nonempty)
    (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) [FiniteDimensional ℝ E] (x : E),
   gradient (fun y ↦ (infDist y C) ^ 2 / 2) x = x - (projectionPoint C hC_nonempty hC_closed hC_convex) x)

#check (projectionPoint_mem :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (C : Set E) (hC_nonempty : C.Nonempty)
    (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) (x : E),
   (projectionPoint C hC_nonempty hC_closed hC_convex) x ∈ C)

#check (projectionPoint_eq_self_of_mem :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (C : Set E) (hC_nonempty : C.Nonempty)
    (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) {y : E} (hy : y ∈ C),
   (projectionPoint C hC_nonempty hC_closed hC_convex) y = y)

#check (metricProjection_eq_self_of_mem :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (C : Set E) (hC_nonempty : C.Nonempty)
    (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) {y : E} (hy : y ∈ C),
   metricProjection C hC_nonempty hC_closed hC_convex y = ⟨y, hy⟩)

#check (projectionPoint_isMinOn :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (C : Set E) (hC_nonempty : C.Nonempty)
    (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) (x : E),
   IsMinOn (fun y ↦ ‖y - x‖ ^ (2 : ℕ) / 2) C
      ((projectionPoint C hC_nonempty hC_closed hC_convex) x))

#check (eq_projectionPoint_of_mem_isMinOn :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (C : Set E) (hC_nonempty : C.Nonempty)
    (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) (x : E) {y : E} (hy : y ∈ C)
    (hmin : IsMinOn (fun z ↦ ‖z - x‖ ^ (2 : ℕ) / 2) C y),
   y = (projectionPoint C hC_nonempty hC_closed hC_convex) x)
