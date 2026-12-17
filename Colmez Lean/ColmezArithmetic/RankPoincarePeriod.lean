import New.Spanning.Unfolding.SeriesPeriod

/-!
# Normalized Poincaré columns and their common period functional

The same nonzero scalar normalizes every column. The upstream Riesz
identity, before passage to the original indexing of the lower row,
gives the common archimedean point and the linear form.
-/
noncomputable section
open New New.Space New.Filling NumberField MeasureTheory
open scoped Classical InnerProductSpace
namespace Colmez.RankFilling

variable {E : Type} [Field E] [CMType E] [WeilData E]
    {𝔰 : Shape} {ε : 𝔰.BesselIndex → ℤˣ} [DiscreteSeries.UnitarySignFrame 𝔰 ε]
    {S : Filling E 𝔰} {V : Space E 𝔰.BesselIndex ε} {l : InfinitePlace E → HCParam ε}
    {kw : InfinitePlace E → ℕ → ℕ} {Y : Grading V S.N 𝔰.κ (2 * 𝔰.ϱ + 1)}
    {η : Gf E 𝔰.κ} (H : S.Fits V l kw Y η) [S.IsAdmissible]

set_option maxHeartbeats 1200000 in
theorem normalized_columns (hj : WeilData.j * Y.genericConst = -(S.M * S.deltaE : E)⁻¹) :
    ∃ (g : GInf E ε) (t : (WeylIndex 𝔰.κ kw → ℂ) →ₗ[ℂ] ℂ)
      (P : EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ]
        levelSpace (V.formRep (typeKernel l ε)) S.stdPrincipalLevel) (d : ℂ),
      d ≠ 0 ∧
      (∀ (p : S.Classes × S.BesselCoord) (z : G E ε),
        (P (.single p 1)).val z = d * ∑' γ : V.Γ, H.cutBessel p (γ.val * z)) ∧
      ∀ (ψ : levelSpace (algFormRep kw 0) S.sourceLevel)
        (w : levelSpace (V.formRep (typeKernel l ε)) S.stdPrincipalLevel),
        ⟪w, P (H.sourceFormCoords ψ)⟫_ℂ =
          ∫ r : Y.besselGroup, Y.sourceFn t (algFormRep kw 0 η ψ.val) r *
            star (w.val (r.val * (g, 1))) ∂Y.besselMeasure := by
  let v : ℝ := volume.real S.stdPrincipalLevel.carrier
  let δ : ℝ := S.defectNorm ^ (-(S.frameScaleDefectExp : ℝ))
  let ν : ℝ := S.unipotentCovolume * δ
  obtain ⟨g,t,w₀,_,h⟩ := H.exists_normalized_poincareMap_eq_rieszMap hj
  let t₀ := ((δ ^ (-(1 / 2 : ℝ)) * (v / (w₀ * Real.sqrt (v * ν))) : ℝ) : ℂ) • t
  let d : ℝ := (Real.sqrt (v * S.unipotentCovolume))⁻¹
  have : IsLevel S.stdPrincipalLevel.toSubgroup :=
    ⟨levelOf_le_stdLevel, S.stdPrincipalLevel.isOpen⟩
  have hv : 0 < v := measureReal_pos_of_isLevel (K := S.stdPrincipalLevel.toSubgroup)
  have hd : 0 < d := inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos hv S.unipotentCovolume_pos))
  refine ⟨g,t₀,(d : ℂ) • H.poincareMap,d,Complex.ofReal_ne_zero.mpr hd.ne',?_,?_⟩
  · intro p z
    change (d : ℂ) * (H.poincareMap (.single p 1)).val z = _
    rw [H.coe_poincareMap]
    simp [Fits.poincareSeries, PiLp.single_apply]
  · intro ψ w
    rw [LinearMap.smul_apply,Complex.coe_smul]
    exact h ψ w

end Colmez.RankFilling
