import ColmezArithmetic.LabelDegree
import Colmez.Overfield

/-!
# Comparing the two marked lines over a common splitting field

The geometric inputs are the two single-pair period identities of
Colmez II.2.9.1 and the degree of the tensor of the quotient lines in
compatible charts. We compute the ideal terms and the conjugate label
in those formulas for arbitrary CM fields, including nonnormal fields.
-/
noncomputable section
open NumberField SharedLean.CM
open scoped Classical Real
namespace Colmez
variable {E K : Type} [Field E] [NumberField E] [IsCMField E] [Field K] [NumberField K]
local notation "G" => (K ≃ₐ[ℚ] K)
local notation "X" => (E →ₐ[ℚ] K)

def splitType (ι : K →ₐ[ℚ] ℂ) (Φ : EmbeddingType E) : Set X :=
  {ρ | ι.comp ρ ∈ Φ.val}

def dualLabel (τ : X) : X := τ.comp (conjugation E).val.toAlgHom

theorem dualLabel_mem (ι : K →ₐ[ℚ] ℂ) (Φ : EmbeddingType E) (τ : X) :
    dualLabel τ ∈ (splitType ι Φ)ᶜ ↔ τ ∈ splitType ι Φ := by
  have h : ι.comp (dualLabel τ) = bar E (ι.comp τ) :=
    AlgHom.ext fun x => IsCMField.complexEmbedding_complexConj E (ι.comp τ).toRingHom x
  change ι.comp (dualLabel τ) ∉ Φ.val ↔ ι.comp τ ∈ Φ.val
  rw [h, Φ.property, not_not]

theorem marked_dualLabel (ι : K →ₐ[ℚ] ℂ) (Φ : EmbeddingType E) (τ : X) :
    (marked (splitType ι Φ)ᶜ (dualLabel τ) : G → ℂ) = marked (splitType ι Φ) τ := by
  apply congrArg av
  funext g
  have h : g • dualLabel τ ∈ (splitType ι Φ)ᶜ ↔ g • τ ∈ splitType ι Φ :=
    dualLabel_mem ι Φ (g • τ)
  by_cases e : g • τ ∈ splitType ι Φ
  · simp only [markedRaw, ind, ite_eq_left e, ite_eq_left (h.mpr e)]
  · simp only [markedRaw, ind, ite_eq_right e, ite_eq_right (mt h.mp e)]

/-- The finite terms Cw and Cz are measured in the full de Rham axes.
The opposite classes use the trace-dual chart. The degree uses the
projected ideals of the cotangent module. -/
structure SplitPeriods (ι : K →ₐ[ℚ] ℂ) (Φ : EmbeddingType E) (τ : X)
    (P : Functional G) (H : ℝ) where
  arch : ℝ
  Cw : ℝ
  Cz : ℝ
  first : 2 * P (marked (splitType ι Φ) τ) =
    (arch : ℂ) - (Cw - (-axisDegree (dualLabel τ) - Cz))
  second : 2 * P (marked (splitType ι Φ)ᶜ (dualLabel τ)) =
    (arch : ℂ) - (Cz - (-axisDegree τ - Cw))
  degree : 2 * (H : ℂ) = -(arch : ℂ) + Real.log (2 * π) +
    (Cw + (axisDegree τ - projectionDegree (splitType ι Φ) τ)) +
    (Cz + (axisDegree (dualLabel τ) - projectionDegree (splitType ι Φ)ᶜ (dualLabel τ)))

variable [IsGalois ℚ K]

theorem SplitPeriods.component {ι : K →ₐ[ℚ] ℂ} {Φ : EmbeddingType E} {τ : X}
    {P : Functional G} {H : ℝ} (d : SplitPeriods ι Φ τ P H) (hτ : ι.comp τ ∈ Φ.val) :
    ComponentIdentity P (conductor K) (marked (splitType ι Φ) τ) H (rootDiscr E) := by
  have ht : τ ∈ splitType ι Φ := hτ
  have hc := (dualLabel_mem ι Φ τ).mpr ht
  have h₁ := d.first
  have h₂ := d.second
  have h₃ := d.degree
  rw [axisDegree_eq] at h₁
  rw [marked_dualLabel, axisDegree_eq] at h₂
  rw [label_correction ht, label_correction hc, marked_dualLabel] at h₃
  unfold ComponentIdentity
  linear_combination h₃ + h₁ / 2 + h₂ / 2

/-- For the induced marked type, both finite computations take place over
the same splitting group. No conductor inflation hypothesis is needed. -/
theorem split_induced_height {η : E →ₐ[ℚ] ℂ} (F : Overfield η) (Φ : EmbeddingType E)
    (hη : η ∈ Φ.val) (ι : K →ₐ[ℚ] ℂ) (ρ : F.L →ₐ[ℚ] K) (hρ : ι.comp ρ = F.lift)
    (P : Functional G) (H : Heights)
    (d : SplitPeriods ι Φ (ρ.comp F.incl) P (H E Φ η))
    (d' : SplitPeriods ι (F.induce Φ) ρ P (F.height H Φ)) :
    2 * F.height H Φ - 2 * H E Φ η = Real.log (rootDiscr F.L / rootDiscr E) := by
  have h : ι.comp (ρ.comp F.incl) ∈ Φ.val := by
    change (ι.comp ρ).comp F.incl ∈ Φ.val
    rwa [hρ, F.restriction]
  have h' : ι.comp ρ ∈ (F.induce Φ).val := by rwa [hρ, F.induce_lift]
  let _ := F.incl.toAlgebra
  exact (induced_height E F.L (fun σ : F.L →ₐ[ℚ] K => σ.comp F.incl)
    (fun _ _ => rfl) (splitType ι Φ) ρ P (conductor K) (d.component h) (d'.component h')).1

end Colmez
