import ColmezArithmetic.StageComparison

/-! # Selecting short independent images on the actual simultaneous source -/
noncomputable section
open New New.Space NumberField SharedLean.CM Module Finset
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Scales RankChain
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)

variable (u : s.ScalarAction hx l hc) [WeilData s.L]

set_option synthInstance.maxHeartbeats 180000 in
set_option maxHeartbeats 900000 in
theorem raw_selection (ha : ArchSize a.Q x) (hf : 1 / 2 ≤ s.fractionKept l)
    (C : s.Source hx l hc →ₗ[ℂ] s.outputSpace hx) (v : s.Comparison hx l hc u C) :
    v.scalar ≠ 0 ∧ ∃ (r : ℕ) (φ : Fin r → s.Source hx l hc),
      (1 - (u.places.card : ℝ) / (l.N - 1 : ℕ) - ((b a.Q x : ℝ)⁻¹) ^ 12) *
        finrank ℂ (s.Source hx l hc) ≤ r ∧
      (∀ i, φ i ∈ s.traceSource hx l hc u ∧ (φ i) ∈ (s.shortGauge hx l hc).integral ∧
        ∀ σ, (s.shortGauge hx l hc).size σ (φ i) ^ 2 ≤ 4 ^ u.places.card *
          RankSource.shortBound (modulus (a := a) (x := x)) u.places.card (k x)
            (A x * Scales.a a.Q x)) ∧
      LinearIndependent ℂ (fun i => C (φ i)) := by
  let sourceGroup : AddCommGroup (s.Source hx l hc) := (s.Source hx l hc).addCommGroup
  have : FiniteDimensional ℂ (s.Source hx l hc) := s.source_finite hx l (s.levels hx l hc)
  have hi := (s.lower_chain hx l hc ha v.Y v.compact).1 0 (m x) (Nat.zero_add _).le
  have hn : 0 < l.N - 1 := Nat.sub_pos_of_lt l.terminal.prime.one_lt
  have hr : 0 < (1 - (u.places.card : ℝ) / (l.N - 1 : ℕ) - ((b a.Q x : ℝ)⁻¹) ^ 12) *
      finrank ℂ (s.Source hx l hc) := by
    rw [u.count, s.source_rank hx l hc]
    exact mul_pos (lt_of_lt_of_le (by norm_num) hf)
      (Nat.cast_pos.mpr (s.dimension_pos hx l (s.levels hx l hc)))
  have hspan := s.gauge_span hx l hc
  unfold initialBound at hspan
  have hd : Submodule.span ℂ ((s.shortGauge hx l hc).short
      (RankSource.shortBound (modulus (a := a) (x := x)) u.places.card (k x)
        (A x * Scales.a a.Q x))) = ⊤ := by rw [u.count]; exact hspan
  have hfix := u.fixed
  unfold FixedBound at hfix
  exact (s.triangle v.Y).image_columns_fixed
    (V := s.Source hx l hc) (Z := s.outputSpace hx) (n := l.N - 1) (A := ℂ ≃+* ℂ) (ι := FinPlace s.L)
    (M := m x) (𝔪 := (s.characters hx l hc).𝔪) (s.characters hx l hc).u (o a.Q x) (R x ^ 8) hi hn u.U u.places u.order
    v.P (b a.Q x) v.loss hr hfix u.commute (s.shortGauge hx l hc)
    (s.gauge_preserved hx l hc u) (modulus (a := a) (x := x)) (k x) (A x * Scales.a a.Q x) hd v.e v.faithful C v.identity

set_option maxHeartbeats 1000000 in
theorem rank_short (ha : ArchSize a.Q x) (hf : 1 / 2 ≤ s.fractionKept l)
    (C : s.Source hx l hc →ₗ[ℂ] s.outputSpace hx) (v : s.Comparison hx l hc u C) :
    v.scalar ≠ 0 ∧ ∃ (r : ℕ) (φ : Fin r → s.Source hx l hc),
      s.fractionKept l * s.dimension hx l (s.levels hx l hc) ≤ (r : ℝ) ∧
      (∀ i, φ i ∈ s.traceSource hx l hc u ∧ Short.IsShort s.rawShort (φ i).val) ∧
      LinearIndependent ℂ (fun i => C (φ i)) := by
  obtain ⟨hne, r, φ, hrank, hφ, hind⟩ := s.raw_selection hx l hc u ha hf C v
  rw [u.count, s.source_rank hx l hc] at hrank
  refine ⟨hne, r, φ, hrank, fun i => ⟨(hφ i).1, ?_⟩, hind⟩
  apply (Short.short_iff (K := (s.levels hx l hc).L 0) (κ := (s.diagram hx).input)
    (e := (s.diagram hx).sourceTwist 0) (φ i) s.rawShort).mp
  refine ⟨(hφ i).2.1, fun σ => ?_⟩
  have h := (hφ i).2.2 σ
  rw [u.count] at h
  exact h

end Colmez.ChosenBottom.Stage
