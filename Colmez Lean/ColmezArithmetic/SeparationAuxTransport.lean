import ColmezArithmetic.SeparationAuxKernel
import ColmezArithmetic.SeparationVacuumRate

/-!
# Transport data for an upper arrow

Only the signed translates of a single vacuum have to satisfy the jet
identity. The arbitrary finite moves will be handled by equivariance.
The tangent in the transported fibre is the coordinate of the same
marked Hodge chart used to take the archimedean means.
-/

noncomputable section
open New New.Space New.stdLattice NumberField SharedLean.CM Real Matrix
open scoped Classical Matrix
namespace Colmez.ChosenBottom.Stage
open Scales
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)

def direction (σ : B.L →+* ℂ) (v : InfinitePlace s.L) := g.z σ (s.index M B v)

theorem direction_ne (σ : B.L →+* ℂ) (v : InfinitePlace s.L) : s.direction M B g σ v ≠ 0 := by
  let i := s.index M B v
  have ht := norm_pos_iff.mpr (B.C.regular σ i)
  have ht' := norm_pos_iff.mpr (B.D.regular σ i)
  have hu : 0 < ‖σ (g.unit i : 𝓞 B.L)‖ :=
    norm_pos_iff.mpr ((map_ne_zero σ).mpr (show ((g.unit i : 𝓞 B.L) : B.L) ≠ 0 from
      fun h => (g.unit i).ne_zero (RingOfIntegers.ext h)))
  have he := g.pairing σ i
  exact fun h => by
    change g.z σ i = 0 at h
    rw [h, norm_zero, zero_pow (by decide : 2 ≠ 0)] at he
    exact (mul_pos (mul_pos ht ht') hu).ne he

abbrev Cells (x r : ℕ) := Rows x (r + 1) × Rows x r

variable [WeilData s.L]

/-- A geometric transport of the standard Fock kernel into a conjugate
Weil space. The scale of its primitive vacuum is given by its log norm. -/
structure JetTransport (σ₀ σ : B.L →+* ℂ) (ρ : ℂ ≃+* ℂ) (r : ℕ) (c₀ : ℂ) (v : ℝ) where
  T : Type
  [field : Field T]
  [cm : CMType T]
  [weil : WeilData T]
  decay : ∀ w : InfinitePlace T, Vacuum.stageRate x ≤ π * (Φ w (WeilData.j : T)).im
  V : Space T (Cells x r) (homSigns 1 1)
  e : InfinitePlace s.L ≃ InfinitePlace T
  β : 𝔸f s.L →+ 𝔸f T
  lattice : ∀ z ∈ stdLattice s.L (Cells x r), β ∘ z ∈ stdLattice T (Cells x r)
  onto : ∀ y ∈ stdLattice T (Cells x r), ∃ z ∈ stdLattice s.L (Cells x r), β ∘ z = y
  reflects : ∀ z : Cells x r → 𝔸f s.L, β ∘ z ∈ stdLattice T (Cells x r) →
    z ∈ stdLattice s.L (Cells x r)
  move : Gf s.L (Cells x r) → Gf T (Cells x r)
  action : ∀ k (z : Cells x r → 𝔸f s.L),
    β ∘ (k.val.val *ᵥ z) = (move k).val.val *ᵥ (β ∘ z)
  Λ : 𝒮 (s.arrowSpace r) →ₛₗ[(ρ : ℂ →+* ℂ)] 𝒮 V
  scales : (s.arrowSpace r).ScalesTranslationsTo V (ρ : ℂ →+* ℂ) β Λ
  jets : ∀ z : Cells x r → 𝔸f s.L,
    IsJetConjugateToPi (ρ : ℂ →+* ℂ) e (s.direction M B g σ₀) (s.direction M B g σ ∘ e.symm)
      ((s.arrowSpace r).finHeisenbergOp z (s.arrowSpace r).vacElem)
      (Λ ((s.arrowSpace r).finHeisenbergOp z (s.arrowSpace r).vacElem))
  c : ℂ
  primitive : Λ (c₀ • (s.arrowSpace r).vacElem) = c • V.vacElem
  norm : ‖c‖ = exp v ^ Fintype.card (Cells x r)

attribute [instance] JetTransport.field JetTransport.cm JetTransport.weil

end Colmez.ChosenBottom.Stage
