import ColmezArithmetic.RankStageFilling
import ColmezArithmetic.RankFillingSeries

/-!
# The stage comparison from individual columns

The column condition refers only to the unscaled rational-kernel
integral of a single source basis vector. It is independent of
residue translates and of the eventual endpoint identity.
-/
noncomputable section
open New New.Space NumberField SharedLean.CM MeasureTheory Measure
open scoped Classical InnerProductSpace

namespace Colmez.ChosenBottom.Stage
open Scales RankChain RankBessel

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    [WeilData s.L] (Y : s.Lower) (ha : ArchSize a.Q x)
    (η : unitary (𝔸f s.L)) (F : s.InitialGrading l Y)
    (t₀ : (s.Input hx 0 → ℂ) →ₗ[ℂ] ℂ) (g : GInf s.L (s.initialSign Y))
open RankFilling

variable {𝔰 : Shape} (D₀ : Filling s.L 𝔰) [D₀.IsAdmissible]
    (σ : D₀.ResidueGL →* s.ResidueGroup hx l hc)
    (T₀ : s.Source hx l hc ≃ₗ[ℂ] Coordinates D₀) {d : ℂ}
    (C : Chart D₀ ((s.triangle Y).space 0 0) (s.characters hx l hc).𝔪 σ)

def ColumnExpansion (d : ℂ) : Prop :=
  ∀ (p : D₀.Classes × D₀.BesselCoord) (z : G s.L (s.initialSign Y)),
    besselSeries F t₀ (g,1) ((s.triangle Y).kernels 0 0 false) (s.initialJ hx l hc)
      (algFormRep (s.diagram hx).input ((s.diagram hx).sourceTwist 0)
        (scalarFin (Rows x 0) η) (T₀.symm (.single p 1)).val) z =
      d * ∑' γ : ((s.triangle Y).space 0 0).Γ, C.seed p (γ.val * z)

omit [D₀.IsAdmissible] in
set_option maxHeartbeats 900000 in
theorem kernel_columns (h : s.ColumnExpansion hx l hc Y η F t₀ g D₀ σ T₀ C d) :
    C.Expansion (s.kernelMap hx l hc Y ha η F t₀ g T₀) d := by
  intro p z
  have hp := s.kernelMap_eval hx l hc Y ha η F t₀ g T₀ (T₀.symm (.single p 1)) z
  rw [T₀.apply_symm_apply] at hp
  exact hp.trans (h p z)

include ha in
set_option maxHeartbeats 1400000 in
theorem amplitude_of_columns (h : s.ColumnExpansion hx l hc Y η F t₀ g D₀ σ T₀ C d) :
    s.AmplitudeIdentity hx l hc Y η F t₀ g D₀ σ T₀ (‖d‖ ^ 2) := by
  let := s.stage_locally_unramified
  intro k p q
  let P := s.kernelMap hx l hc Y ha η F t₀ g T₀
  have hp := s.translated_pair hx l hc Y ha η F t₀ g T₀ (σ k)
    (T₀.symm (.single p 1)) (T₀.symm (.single q 1))
  rw [T₀.apply_symm_apply, T₀.apply_symm_apply] at hp
  have hi := inner_conj_symm (𝕜 := ℂ) (s.residueAction hx l hc Y (σ k) (P (.single q 1)))
    (P (.single p 1))
  have hh := congrArg (starRingEnd ℂ) hp
  rw [map_mul, Complex.conj_ofReal, ← Complex.star_def] at hh
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (s.levelVolume_pos hx l hc).ne')
  exact hh.symm.trans (hi.trans (Chart.translated_inner
    (s.kernel_columns hx l hc Y ha η F t₀ g D₀ σ T₀ C h) k p q))

set_option maxHeartbeats 1500000 in
theorem seesaw_of_columns (compact : (Y (m x)).IsStd)
    (hd : d ≠ 0) (hb : D₀.b = (b a.Q x : ℝ))
    (h : s.ColumnExpansion hx l hc Y η F t₀ g D₀ σ T₀ C d)
    (u : s.ScalarAction hx l hc) (A₀ : s.Source hx l hc →ₗ[ℂ] s.outputSpace hx)
    (z : ℂ) (hz : ∀ φ ∈ s.traceSource hx l hc u,
      s.endpoint hx Y ha compact ((s.triangle Y).principalChain
        (s.characters hx l hc).u (o a.Q x) (R x ^ 8)
        (s.lowerPeriod hx l hc Y ha F t₀ (g,1) φ)) = z • A₀ φ) :
    s.Seesaw hx l hc u ha A₀ :=
  s.seesaw_of_filling hx l hc Y ha η F t₀ g D₀ σ T₀ compact
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hd)) hb
    (s.amplitude_of_columns hx l hc Y ha η F t₀ g D₀ σ T₀ C h) u A₀ z hz

end Colmez.ChosenBottom.Stage
