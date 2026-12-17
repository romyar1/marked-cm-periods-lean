import ColmezArithmetic.GoodRowSpectrum
import ColmezArithmetic.GoodTeich

/-!
# The smooth factor with its actual local actions
-/

noncomputable section
open New NumberField SharedLean.CM Finset
open scoped Classical Pointwise
namespace Colmez.ChosenBottom.Stage
open Scales

attribute [local instance] rayPrime
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S))
    (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val)
open Local.Good Local.Ordinary Local.Fixed MvPowerSeries

variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] (e : I ≃ InfinitePlace s.L)
    (P : Parameters I T p.val) (i : I)
    (D : s.RowCoordinates M B p ι e i → MvPowerSeries I ℂ_[p.val]) (ζ : ℂ_[p.val])

/-- Smooth coordinates on the factor belonging to the given prime
of the CM field. Restriction of an ambient function to this axis
is smooth in the restricted coordinates. -/
structure SmoothFactor : Prop where
  chart : SplitCoordinates D
  smooth : ∀ x, D x ∈ P.base.ring
  restriction : ∀ j, rescale (Pi.single i 1) (P.u j) ∈
    Local.SmoothChart.functions (fun x => rescale (Pi.single i 1) (D x))
      (fun x => by simp [chart.origin])
  order : IsPrimitiveRoot ζ (p.val ^ s.rowHeight M B p ι e i - 1)
  action : ∀ x, rescale (s.rowUnit M B p ι e i ζ) (D x) =
    C (rowAction (s.rowSize M B p ι e i) ζ x) * D x
  multiplication : Preserves D chart.origin (fun _ => (p.val : ℂ_[p.val]))

omit [IsGalois ℚ K] in
theorem factor_restricts (h : s.SmoothFactor M B p ι e P i D ζ) (j : T) :
    ∃ F : MvPowerSeries (s.RowCoordinates M B p ι e i) ℂ_[p.val], Integral F ∧
      rescale (Pi.single i 1) (P.u j) = rescale (Pi.single i 1) (F.subst D) := by
  obtain ⟨g,hg⟩ := (Local.SmoothChart.mem_iff _ _).mp (h.restriction j)
  refine ⟨seriesToCp g,?_,?_⟩
  · intro a
    simpa [seriesToCp] using mem_valRingCp.mp (coeff a g).property
  rw [rescale_subst h.chart.origin]
  exact hg.symm

omit [IsGalois ℚ K] in
theorem unramifiedAxis_of_factor (h : s.SmoothFactor M B p ι e P i D ζ) :
    UnramifiedAxis P i (s.rowSize M B p ι e i) (s.initialRow M B p ι e i) :=
  ⟨D,s.rowUnit M B p ι e i ζ,ζ,h.chart,h.smooth,s.factor_restricts M B p ι e P i D ζ h,
    h.order,s.rowUnit_value M B p ι e i ζ (s.initialRow M B p ι e i) i (s.own_row M B p ι e i),h.action,h.multiplication⟩

/-- The uniformizer is an actual algebraic integer. Its action on
the marked variables is obtained from the given embeddings. -/
def FactorWithUniformizer : Prop :=
  ∃ (h : s.SmoothFactor M B p ι e P i D ζ) (z : 𝓞 s.L),
    z ∈ (s.localPlace M B p ι e i).asIdeal ∧ z ∉ (s.localPlace M B p ι e i).asIdeal ^ 2 ∧
    IteratedRows D (fun j => s.valueAt M B p ι (e j) z) ∧
    Preserves D h.chart.origin (fun j => s.valueAt M B p ι (e j) z)

omit [IsGalois ℚ K] in
theorem rowChart_of_factor (h : s.FactorWithUniformizer M B p ι e P i D ζ) :
    ∃ v : I → ℂ_[p.val], RowChart P i (s.rowRamification M B p ι e i)
      (s.rowSize M B p ι e i) (s.initialRow M B p ι e i) D v (s.rowUnit M B p ι e i ζ) ζ := by
  obtain ⟨H,z,hz,hz',hi,hp⟩ := h
  refine ⟨fun j => s.valueAt M B p ι (e j) z,s.rowRamification_pos M B p ι e i,
    H.chart,H.smooth,s.factor_restricts M B p ι e P i D ζ H,H.order,
    s.rowUnit_value M B p ι e i ζ (s.initialRow M B p ι e i) i (s.own_row M B p ι e i),
    H.action,s.row_uniformizer_norm M B p ι e i z hz hz' (s.own_row M B p ι e i),
    hi,?_,hp,H.multiplication⟩
  exact s.localSpectrum M B p ι e i D z hz hz' H.order H.action
    (s.rowUnit_support M B p ι e i H.order H.action) (s.rowUnit_value M B p ι e i ζ)
end Colmez.ChosenBottom.Stage
