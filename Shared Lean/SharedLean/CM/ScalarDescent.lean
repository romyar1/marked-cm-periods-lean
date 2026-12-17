import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90

/-!
# Descending a scalar whose conjugates have principal ratios

A semilinear action on a commutative algebra need only satisfy the
composition law on the orbit being considered. Hilbert 90 gives a
single rescaling in the field that fixes the chosen unit.
-/
namespace SharedLean.CM
open groupCohomology
variable {F E A : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [CommRing A] [Nontrivial A] [Algebra E A]

theorem fixed_rescaling (s : (E ≃ₐ[F] E) → A →+* A) (u : Aˣ)
    (composition : ∀ g h, s (g * h) u.val = s g (s h u.val))
    (scalar : ∀ g x, s g (algebraMap E A x) = algebraMap E A (g x))
    (principal : ∀ g, ∃ c : E, u.val = algebraMap E A c * s g u.val) :
    ∃ r : Eˣ, ∀ g, s g (algebraMap E A r.val * u.val) = algebraMap E A r.val * u.val := by
  choose c hc using principal
  have hn (g) : c g ≠ 0 := fun hz => u.ne_zero (by simpa only [hz,map_zero,zero_mul] using hc g)
  let f (g) : Eˣ := Units.mk0 (c g) (hn g)
  have hf : IsMulCocycle₁ f := by
    intro g h
    apply Units.ext
    rw [AlgEquiv.smul_units_def]
    change c (g * h) = g (c h) * c g
    apply (algebraMap E A).injective
    apply (u.isUnit.map (s (g * h))).mul_left_inj.mp
    rw [← hc (g*h),map_mul,composition]
    have he := congrArg (s g) (hc h)
    rw [map_mul,scalar] at he
    exact (hc g).trans ((congrArg (algebraMap E A (c g) * ·) he).trans
      (by rw [← mul_assoc,mul_comm (algebraMap E A (c g))]))
  obtain ⟨r,hr⟩ := isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units f hf
  refine ⟨r,fun g => ?_⟩
  have hg : g r.val = c g * r.val := congrArg Units.val (div_eq_iff_eq_mul.mp (hr g))
  rw [map_mul,scalar,hg,map_mul,mul_comm (algebraMap E A (c g)),mul_assoc,← hc g]

end SharedLean.CM
