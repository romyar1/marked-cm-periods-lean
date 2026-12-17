import ColmezArithmetic.Polarization
import SharedLean.CM.LocalGenerator

/-!
# CM models with paired Hodge charts

The CM type is indexed over a Galois splitting field. The schemes,
the polarization, and the two primitive frames live over a possibly
larger field. All global heights below use the Faltings height function
of the given abelian scheme.
-/
noncomputable section
open NumberField SharedLean.CM New.Colmez Module
open scoped Classical Real
namespace Colmez
variable {E K L : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Field L] [NumberField L]

theorem local_integral_labels {ι : Type} (e : ι → E →ₐ[ℚ] L) :
    IsLocallyMonogenic (fun i => integralLabel (e i)) := by
  intro i P hp hn
  let q := P.comap (integralLabel (e i))
  have hq : q.IsPrime := Ideal.comap_isPrime _ P
  have hzero : q ≠ ⊥ := by
    have hx : (P.absNorm : 𝓞 E) ∈ q := by
      rw [show q = _ from rfl, Ideal.mem_comap, map_natCast]
      exact Ideal.absNorm_mem P
    intro he
    rw [he, Ideal.mem_bot] at hx
    exact hn (Ideal.absNorm_eq_zero_iff.mp (by exact_mod_cast hx))
  have := hq.isMaximal hzero
  have := Ring.HasFiniteQuotients.finiteQuotient hzero
  exact exists_local_generator hzero

variable [IsCMField E]

/-- Geometric inputs at one CM type. For the second scheme the CM
action is conjugated, as in the isogeny calculation of the paper. -/
structure CMModel (η : K →ₐ[ℚ] ℂ) (Φ : EmbeddingType E) where
  L : Type
  [fieldL : Field L]
  [numberL : NumberField L]
  φ : K →ₐ[ℚ] L
  n : ℕ
  size : 2 * n = finrank ℚ E
  τ : Fin n → E →ₐ[ℚ] K
  distinct : Function.Injective τ
  covers : Set.range τ = splitType η Φ
  C : HodgeChart L n
  D : HodgeChart L n
  frame : CyclicFrame (fun i => φ.comp (τ i)) C.lattice
  frame' : CyclicFrame (fun i => φ.comp (τ i)) D.lattice
  pair : C.Paired D
  isogeny : HodgeChart.Isogeny C D (fun i => φ.comp (τ i))

attribute [instance] CMModel.fieldL CMModel.numberL

namespace CMModel
variable {η : K →ₐ[ℚ] ℂ} {Φ : EmbeddingType E} (B : CMModel η Φ)

def height : ℝ := B.C.height - B.n * Real.log (2 * π) / 2

def Periods (P : Functional (K ≃ₐ[ℚ] K)) : Prop :=
  ∀ i, Nonempty (SplitPeriods η Φ (B.τ i) P (B.C.part B.D i))

omit [IsCMField E] in
theorem height_dual : B.D.height = B.C.height :=
  B.isogeny.heights (label_comp_injective B.distinct B.φ) (local_integral_labels _)
    B.frame B.frame' B.pair B.size

omit [IsCMField E] in
theorem mark (i : Fin B.n) : η.comp (B.τ i) ∈ Φ.val := by
  change B.τ i ∈ splitType η Φ
  rw [← B.covers]
  exact Set.mem_range_self _

variable [IsGalois ℚ K] {P Z : Functional (K ≃ₐ[ℚ] K)}

/-- The period-height relation obtained from the two single-pair
period formulas at each mark and the compatible integral charts. -/
theorem period_height (h : B.Periods P) :
    (B.height : ℂ) = -P (total (splitType η Φ)) - conductor K (total (splitType η Φ)) / 2 := by
  have : NeZero B.n := ⟨fun e => (finrank_pos (R := ℚ) (M := E)).ne'
    (B.size.symm.trans (by simp [e]))⟩
  rw [← B.covers]
  apply HodgeChart.colmez_height B.distinct local_integral_labels B.frame B.frame'.dual B.pair
    B.height_dual
  intro i
  rw [B.covers]
  exact (Classical.choice (h i)).component (B.mark i)

/-- Height corollary for a CM field which need not be Galois. -/
theorem height_of_formula [IsCMField K] (h : B.Periods P)
    (hper : PeriodFormula (conjugation K) P Z) :
    (B.height : ℂ) = -Z (total (splitType η Φ)) - conductor K (total (splitType η Φ)) / 2 := by
  refine height_of_period (conjugation K) _ ?_ P Z (conductor K) hper _ (B.period_height h)
  intro τ
  have he : η.comp ((conjugation K).val • τ) = bar E (η.comp τ) :=
    AlgHom.ext fun x => IsCMField.complexEmbedding_complexConj K η.toRingHom (τ x)
  change η.comp ((conjugation K).val • τ) ∈ Φ.val ↔ η.comp τ ∉ Φ.val
  rw [he, Φ.property]

end CMModel
end Colmez
