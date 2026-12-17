import ColmezArithmetic.GraphPolarizedHeight

/-!
# A marked dual height gives a polarized presentation

The two normalized tangent lattices have cyclic frames. Extending the
field to principalize their projections preserves the normalization of
the initial complex fibre and the metric height.
-/
noncomputable section
open New New.Arakelov New.Variety CategoryTheory AlgebraicGeometry CommRingCat
open NumberField SharedLean.CM
open scoped Classical
namespace Colmez
attribute [local instance] PresentedPair.abelian PresentedPair.abelian'
  PresentedPair.action PresentedPair.action'
  PolarizedCharts.abelian PolarizedCharts.abelian' PolarizedCharts.action PolarizedCharts.action'
variable {E K : Type} [Field E] [NumberField E] [IsCMField E]
    [Field K] [NumberField K] [IsGalois ℚ K]
    {η : K →ₐ[ℚ] ℂ} {S : EmbeddingType E} {h : ℝ}

set_option synthInstance.maxHeartbeats 240000 in
set_option maxHeartbeats 3400000 in
theorem PolarizedCharts.presentation {F : IntermediateField ℚ ℂ} [NumberField F]
    {ψ : K →ₐ[ℚ] F} (P : PolarizedCharts (fun i => ψ.comp (typeLabel η S i)))
    (ρ : E →ₐ[ℚ] K) (hψ : ∀ x, F.val (ψ x) = η x)
    (lift : CMExponential.SimultaneousTransport) : PolarizedHeight η S (faltingsHeight P.A) := by
  have hi := label_comp_injective (typeLabel_injective η S) ψ
  let σ := F.val.toRingHom
  have sm := (P.U σ).dimension
  have sm' := (P.V σ).dimension
  let X := P.C.hodge sm hi P.U
  let Y := P.D.hodge sm' hi P.V
  have hx := P.C.cyclicFrame (P.U σ) sm (typeDimension_eq η S ρ)
  have hy := P.D.cyclicFrame (P.V σ) sm' (typeDimension_eq η S ρ)
  obtain ⟨T,hT,hFT,px,py⟩ := Generator.principal_pair X Y hx hy
  let := (IntermediateField.inclusion hFT).toAlgebra
  let φ := algebraMap F T
  let τ := T.val.toRingHom
  rw [← CMExponential.height_pullback P.U sm (T := T)]
  exact PolarizedHeight.of_principal η S ρ (φ.toRatAlgHom.comp ψ) lift
    (A := (Over.pullback (intBase F T)).obj P.A) (B := (Over.pullback (intBase F T)).obj P.B)
    (P.C.baseChange sm hi P.U φ) (P.D.baseChange sm' hi P.V φ)
    (fun ν => P.Λ (ν.comp φ)) (fun ν => (P.U (ν.comp φ)).baseChange φ ν)
    (fun ν => (P.V (ν.comp φ)).baseChange φ ν) τ hψ
    (P.pol.baseChange φ τ) (CMExponential.baseChange_diagonal φ τ _ _ P.forward)
    (CMExponential.baseChange_diagonal φ τ _ _ P.backward)
    (X.extend_frame T hx φ.toRatAlgHom rfl) (Y.extend_frame T hy φ.toRatAlgHom rfl) px py

set_option maxHeartbeats 1400000 in
theorem DualHeight.polarized_pair (hh : DualHeight η S h)
    (lift : CMExponential.SimultaneousTransport) : PolarizedHeight η S h := by
  obtain ⟨F,hF,ψ,P,hψ,hP⟩ := hh.polarized_charts
  obtain ⟨ρ,_⟩ := hh
  rw [hP]
  exact P.presentation ρ hψ lift

end Colmez
