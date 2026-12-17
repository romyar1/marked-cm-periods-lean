import ColmezArithmetic.RankFillingBlocks
import ColmezArithmetic.RankStageAmplitude

/-!
# From the actual double integral to normalized filling blocks

The stage field is unramified over its maximal real subfield.
The exact remaining integral comparison is written in terms of
one covector and one positive factor for every pair of columns
and every residue translate.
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

omit [WeilData s.L] in
theorem stage_locally_unramified : LocallyUnramifiedCM s.L := by
  let := a.t
  have hd : 5040 ∣ q a.Q x :=
    a.data.factorial.trans (a.refined.base_dvd.trans (dvd_mul_right _ _))
  obtain ⟨c,hc'⟩ := hd
  have hz := s.prim.pow (q_pos a.Q_pos x) (hc'.trans (mul_comm _ _))
  have : HasPrimitiveRoot5040 s.L := ⟨⟨_,hz⟩⟩
  infer_instance

variable {𝔰 : Shape} (D₀ : Filling s.L 𝔰)
    (σ : D₀.ResidueGL →* s.ResidueGroup hx l hc)
    (T₀ : s.Source hx l hc ≃ₗ[ℂ] Coordinates D₀)
    {c : ℝ} (hc₀ : 0 < c)

def AmplitudeIdentity (c : ℝ) : Prop :=
  ∀ (k : D₀.ResidueGL) (p q : D₀.Classes × D₀.BesselCoord),
    star (s.translatedAmplitude hx l hc Y η F t₀ g (σ k)
      (T₀.symm (.single p 1)) (T₀.symm (.single q 1))) =
      (c : ℂ) * D₀.amplitudeSum .full .univ p.1 k q.1 (p.2,q.2)

private theorem cancel_factors {u c v : ℝ} (hu : 0 < u) (hc : 0 < c) (hv : 0 < v) (z : ℂ) :
    ((u / (u * c * v) : ℝ) : ℂ) * ((c : ℂ) * z) = z / v := by
  have hu' := Complex.ofReal_ne_zero.mpr hu.ne'
  have hc' := Complex.ofReal_ne_zero.mpr hc.ne'
  have hv' := Complex.ofReal_ne_zero.mpr hv.ne'
  push_cast
  field_simp

include hc₀ in
set_option maxHeartbeats 1100000 in
theorem filling_blocks (he : s.AmplitudeIdentity hx l hc Y η F t₀ g D₀ σ T₀ c) :
    Blocks D₀ (fun k ↦ s.residueAction hx l hc Y (σ k))
      ((Real.sqrt (s.levelVolume hx l hc * c * D₀.unipotentCovolume) : ℂ)⁻¹ •
        s.kernelMap hx l hc Y ha η F t₀ g T₀) := by
  intro k p q
  have hv := s.levelVolume_pos hx l hc
  have hν := D₀.unipotentCovolume_pos
  have hw := mul_pos (mul_pos hv hc₀) hν
  have h := s.normalized_pair hx l hc Y ha η F t₀ g T₀ hw (σ k) (.single p 1) (.single q 1)
  have hh := congrArg (starRingEnd ℂ) h
  let P := (Real.sqrt (s.levelVolume hx l hc * c * D₀.unipotentCovolume) : ℂ)⁻¹ •
    s.kernelMap hx l hc Y ha η F t₀ g T₀
  have hi := inner_conj_symm (𝕜 := ℂ) (s.residueAction hx l hc Y (σ k) (P (.single q 1)))
    (P (.single p 1))
  refine hi.symm.trans (hh.trans ?_)
  rw [map_mul, Complex.conj_ofReal, ← Complex.star_def, he]
  exact cancel_factors hv hc₀ hν _

end Colmez.ChosenBottom.Stage
