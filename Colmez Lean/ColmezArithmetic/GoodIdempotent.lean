import ColmezArithmetic.GoodSmoothNatural

/-!
# Multiplication laws on the projected factor
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries SmoothChart Ordinary

variable {I T S : Type} [Fintype I] [DecidableEq I] [Fintype T] [Fintype S]
    {p : ℕ} [Fact p.Prime] {P : Parameters I T p} {i : I}
    {D : S → MvPowerSeries I ℂ_[p]} {hd : ∀ x, (D x).constantCoeff = 0}

/-- The projection onto a formal factor takes smooth ambient
functions to functions in its coordinates. The idempotent fixes
the chosen Lie axis and acts identically on the factor. -/
structure Projection (P : Parameters I T p) (i : I)
    (D : S → MvPowerSeries I ℂ_[p]) (hd : ∀ x, (D x).constantCoeff = 0) (r : I → ℂ_[p]) : Prop where
  axis : r i = 1
  factor : ∀ x, rescale r (D x) = D x
  pullback : ∀ j, rescale r (P.u j) ∈ functions D hd

variable {r : I → ℂ_[p]}

omit [Fintype I] in
theorem Projection.restricts (H : Projection P i D hd r) (j : T) :
    rescale (Pi.single i 1) (P.u j) ∈
      functions (fun x => rescale (Pi.single i 1) (D x)) (fun x => by simp [hd]) := by
  have he : r * Pi.single i 1 = Pi.single i 1 := by
    funext k
    by_cases hk : k = i
    · subst k
      simp [H.axis]
    simp [Pi.single_eq_of_ne hk]
  obtain ⟨g,hg⟩ := (mem_iff _ _).mp (H.pullback j)
  refine (mem_iff _ _).mpr ⟨g,?_⟩
  rw [← rescale_subst hd,hg,rescale_rescale,he]

omit [DecidableEq I] in
theorem Projection.preserves (H : Projection P i D hd r) (hs : ∀ x, D x ∈ P.base.ring)
    {v : I → ℂ_[p]} (hv : SmoothAction P v) (x : S) :
    rescale v (D x) ∈ functions D hd := by
  have h : rescale v (D x) ∈ functions P.u P.zero :=
    smooth_rescale (A := P.u) (ha := P.zero) hv (hs x)
  have h' := smooth_rescale H.pullback h
  rwa [rescale_rescale,mul_comm v r,← rescale_rescale,H.factor] at h'

section

variable {K : Type} [Field K] {u r : I → K} {c : K} {D : MvPowerSeries I K}

omit [Fintype I] [DecidableEq I] in
/-- A nonzero eigencharacter kills all components complementary
to the support of the acting element. -/
theorem projection_eigenvector (he : u * r = u) (hc : c ≠ 0)
    (h : rescale u D = C c * D) : rescale r D = D := by
  have h' := congrArg (rescale r) h
  have hr : rescale r (C c : MvPowerSeries I K) = C c := by
    rw [rescale_eq_subst,subst_C]
  rw [rescale_rescale,he,h,map_mul,hr] at h'
  have hn : (C c : MvPowerSeries I K) ≠ 0 := by
    intro hh
    exact hc (by simpa using congrArg constantCoeff hh)
  exact (mul_left_cancel₀ hn h').symm

end

end Colmez.Local.Good
