import ColmezArithmetic.RectErrors
import ColmezArithmetic.Inflation

/-!
# The comparison on CM splitting fields

Both normalized logarithms can be transported to a larger Galois
splitting field. The finite terms reduce to the root discriminant and
the conductor of the mark, while the period is inflated from the
smaller field.
-/
noncomputable section
open NumberField SharedLean.CM
open scoped Classical Real
namespace Colmez

def CMCompatibleRatios (ω : Qbar →ₐ[ℚ] ℂ) (P : AbsolutePeriod) : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K]
    {E : Type} [Field E] [NumberField E] [IsCMField E]
    (j : K →ₐ[ℚ] Qbar) {T : EmbeddingType E} (B : CMModel (ω.comp j) T),
    B.Compatible → ∀ b : B.Betti, b.IsRational → ∀ i : Fin B.n,
      ∃ x y, b.Symbol (periodOn P j) i x y ∧ b.OppositeSymbol i x y (periodOn P j)

variable {K F E : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Field F] [NumberField F] [IsGalois ℚ F] [Field E] [NumberField E] [IsCMField E]
    {ω : Qbar →ₐ[ℚ] ℂ} {P : AbsolutePeriod} {T : EmbeddingType E}

theorem CMModel.Betti.symbol_conductor {η : K →ₐ[ℚ] ℂ} {B : CMModel η T} (b : B.Betti)
    (Q : Functional (K ≃ₐ[ℚ] K)) (i : Fin B.n) (x y : B.Lˣ) :
    b.Symbol Q i x y ↔ 2 * Q (marked (splitType η T) (B.τ i)) = (b.arch i : ℂ) -
      (conductor K (marked (splitType η T) (B.τ i)) - Real.log (rootDiscr E) +
        conductor K (marked (splitType η T) (B.τ i))) := by
  have ht : B.τ i ∈ splitType η T := B.mark i
  have hd := (dualLabel_mem η T _).mpr ht
  rw [b.symbol_iff,projected_log ht,projected_log hd,full_log,axisDegree_eq,
    projectionDegree_eq ht,projectionDegree_eq hd,marked_dualLabel]

theorem CMModel.Betti.symbol_inflation {j : K →ₐ[ℚ] Qbar} (φ : F →ₐ[ℚ] K)
    {B : CMModel (ω.comp j) T} {D : CMModel (ω.comp (j.comp φ)) T} (b : B.Betti) (d : D.Betti)
    {i : Fin B.n} {k : Fin D.n} (hi : B.τ i = φ.comp (D.τ k)) (ha : b.arch i = d.arch k)
    {u v : D.Lˣ} (hs : d.Symbol (periodOn P (j.comp φ)) k u v) (x y : B.Lˣ) :
    b.Symbol (periodOn P j) i x y := by
  have ht : ((ω.comp j).comp φ).comp (D.τ k) ∈ T.val := D.mark k
  rw [b.symbol_conductor,hi,ha,period_inflation,conductor_inflation φ _ _ _ ht]
  exact (d.symbol_conductor _ _ _ _).mp hs

end Colmez
