module

public import ReasLib.Analysis.Convex.StrongSet

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Definition 13.22 (1), primitive geometric property: every chord point carries the prescribed
closed ball inside the set. Positivity and nonemptiness are recorded by StronglyConvexWith. -/
#check (Set.StrongConvex : Set E → ℝ → Prop)

/- Helper for Definition 13.22: the strong-convexity radius is nonnegative when the modulus is
nonnegative and the interpolation weight lies in `[0, 1]`. -/
#check (Set.strong_convex_radius_nonneg :
  ∀ {σ t : ℝ} {x y : E}, 0 ≤ σ → t ∈ Set.Icc (0 : ℝ) 1 →
    0 ≤ ((σ / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ)))

/- Helper for Definition 13.22: increasing the modulus increases the closed-ball radius in the
strong-convexity inclusion. -/
#check (Set.strong_convex_radius_mono :
  ∀ {σ τ t : ℝ} {x y : E}, σ ≤ τ → t ∈ Set.Icc (0 : ℝ) 1 →
    ((σ / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ)) ≤
      ((τ / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ)))

/- Definition 13.22: lowering the modulus preserves the primitive strong-convexity property. -/
#check (Set.StrongConvex.mono :
  ∀ {C : Set E} {σ τ : ℝ}, σ ≤ τ → Set.StrongConvex C τ → Set.StrongConvex C σ)

/- Definition 13.22 (1): a nonempty set C is σ-strongly convex for σ > 0 when every closed ball
centered at t • x + (1 - t) • y with radius (σ / 2) * t * (1 - t) * ‖x - y‖² is contained in C,
for all x, y ∈ C and t ∈ [0, 1]. -/
#check (Set.StronglyConvexWith : Set E → ℝ → Prop)

/- Definition 13.22: positive-modulus strong convexity supplies the primitive inclusion property. -/
#check (Set.instFactStrongConvexOfStronglyConvexWith :
  ∀ {C : Set E} {σ : ℝ} [Set.StronglyConvexWith C σ], Fact (Set.StrongConvex C σ))

/- Definition 13.22 (1): the defining closed-ball inclusion follows from positive-modulus strong
convexity. -/
#check (Set.StronglyConvexWith.segment_closedBall_subset :
  ∀ {C : Set E} {σ : ℝ}, Set.StronglyConvexWith C σ →
    ∀ {x y : E}, x ∈ C → y ∈ C → ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
      Metric.closedBall (t • x + (1 - t) • y)
        ((σ / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ)) ⊆ C)

/- Definition 13.22: the primitive strong-convexity property implies convexity for nonnegative
modulus. -/
#check (Set.StrongConvex.convex :
  ∀ {C : Set E} {σ : ℝ}, Set.StrongConvex C σ → 0 ≤ σ → Convex ℝ C)

/- Definition 13.22: a nonempty strongly convex set with positive modulus is convex. -/
#check (Set.StronglyConvexWith.convex :
  ∀ {C : Set E} {σ : ℝ}, Set.StronglyConvexWith C σ → Convex ℝ C)

variable {σ : ℝ}

/- Definition 13.22: the whole space satisfies the primitive inclusion for every real modulus. -/
#check (Set.strongConvex_univ : Set.StrongConvex (Set.univ : Set E) σ)

/- Definition 13.22 (1): the whole space is nonempty and strongly convex for every positive
modulus. -/
#check (Set.instStronglyConvexWithUniv :
  ∀ {σ : ℝ} [Fact (0 < σ)], Set.StronglyConvexWith (Set.univ : Set E) σ)

/- Definition 13.22 (2): a set is strongly convex if it is σ-strongly convex for some positive
modulus σ, with nonemptiness included in StronglyConvexWith. -/
#check (Set.StronglyConvex : Set E → Prop)

end
