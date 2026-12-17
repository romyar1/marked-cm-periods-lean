import ColmezArithmetic.SeparationVacuumConjugate
import ColmezArithmetic.SeparationVacuumRate
import ColmezArithmetic.SeparationAuxTransport
import Lib.General.Geometry.GaloisCovers

/-!
# The primitive rank-one conjugacy input on a marked stage

The Tate scalar ranges over a fixed finite subset of the bottom
field. This gives one archimedean decay estimate simultaneously for
every complex automorphism and every sufficiently large stage.
-/

noncomputable section
open New New.Space NumberField SharedLean.CM Real Filter Finset
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Scales Vacuum
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)

theorem units_for_tate : UnitCertificate s.L := by
  let := a.t
  have : IsCyclotomicExtension {q a.refined.Q x} a.F s.L := s.cycl
  exact a.refined.unit_certificate x s.induced

variable [W : WeilData s.L] (σ₀ : B.L →+* ℂ) (c : (B.L →+* ℂ) → ℂ) (D : Finset a.F)

/-- One rank-one identity at the distinguished embedding and each
of its conjugates. The normalization refers to the very same
section at all embeddings of the field of definition. The chosen
unit vacuum can have different phases for different lifts of a
single embedding. Only the complex norm descends to that embedding. -/
structure RankOne : Prop where
  skew : W.j = -1 / algebraMap a.F s.L (a.imaginary : a.F)
  primitive : ∀ σ, c σ ≠ 0
  conjugate : ∀ ρ : ℂ ≃+* ℂ, ∃ T : Tate s.L ρ, (∃ t ∈ D, T.t = algebraMap a.F s.L t) ∧
    ∃ c' : ℂ, ‖c'‖ = ‖c ((ρ : ℂ →+* ℂ).comp σ₀)‖ ∧
      T.Germ s.units_for_tate (s.direction M B g σ₀)
        (s.direction M B g ((ρ : ℂ →+* ℂ).comp σ₀)) (c σ₀) c'

def DecayRange (a : ChosenBottom S ((ω.comp j).comp τ)) (D : Finset a.F) (x : ℕ) : Prop :=
  ∀ t ∈ D, ∀ σ : a.F →+* ℂ, 0 < (σ (-1 / (a.imaginary : a.F) / t)).im →
    stageRate x ≤ π * (σ (-1 / (a.imaginary : a.F) / t)).im

theorem decay_range : ∀ᶠ x : ℕ in atTop, DecayRange a D x := by
  filter_upwards [finite_rates (D.image fun t => -1 / (a.imaginary : a.F) / t)] with x hx
  exact fun t ht => hx _ (mem_image_of_mem _ ht)

theorem conjugate_decay {ρ : ℂ ≃+* ℂ} (T : Tate s.L ρ)
    (hj : W.j = -1 / algebraMap a.F s.L (a.imaginary : a.F))
    (ht : ∃ t ∈ D, T.t = algebraMap a.F s.L t) (hD : DecayRange a D x) :
    let W' := T.weil s.units_for_tate
    ∀ w : InfinitePlace (Fibre s.L ρ), stageRate x ≤ π * (Φ w W'.j).im := by
  obtain ⟨t,ht,he⟩ := ht
  intro W' w
  let f : s.L →+* ℂ := @New.Φ (Fibre s.L ρ) _ _ w
  have hi : (f.comp (algebraMap a.F s.L)) (-1 / (a.imaginary : a.F) / t) = Φ w W'.j := by
    change f (algebraMap a.F s.L (-1 / (a.imaginary : a.F) / t)) = f (W.j / T.t)
    simp only [map_div₀, map_neg, map_one, hj, he]
  rw [← hi]
  exact hD t ht _ (by rw [hi]; exact W'.im_pos w)

theorem RankOne.at_embedding (h : s.RankOne M B g σ₀ c D) (σ : B.L →+* ℂ) :
    ∃ ρ : ℂ ≃+* ℂ, (ρ : ℂ →+* ℂ).comp σ₀ = σ ∧
      ∃ T : Tate s.L ρ, (∃ t ∈ D, T.t = algebraMap a.F s.L t) ∧
        ∃ c' : ℂ, ‖c'‖ = ‖c σ‖ ∧
          T.Germ s.units_for_tate (s.direction M B g σ₀) (s.direction M B g σ) (c σ₀) c' := by
  obtain ⟨ρ,hρ⟩ := New.exists_ringEquiv_extend rfl σ₀ σ σ₀.injective σ.injective
  have he : (ρ : ℂ →+* ℂ).comp σ₀ = σ := RingHom.ext hρ
  refine ⟨ρ,he,?_⟩
  rw [← he]
  exact h.conjugate ρ

end Colmez.ChosenBottom.Stage
