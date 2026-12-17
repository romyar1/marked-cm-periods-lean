import ColmezArithmetic.GraphPolarizedPresentation
import ColmezArithmetic.CompatibleInduction

/-!
# Compatible CM models from polarized presentations

Use the original actions in the isogeny chart. This retains the exact
exponentials, section coordinates and metric data of the presentation
when reading it as a CM model.
-/
noncomputable section
open New New.Arakelov CategoryTheory AlgebraicGeometry CommRingCat NumberField SharedLean.CM
open scoped Classical
namespace Colmez
attribute [local instance] PresentedPair.abelian PresentedPair.abelian'
  PresentedPair.action PresentedPair.action'
variable {E L K : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    [Field K] [NumberField K] {n : ℕ} {e : Fin n → E →ₐ[ℚ] L}

set_option maxHeartbeats 1600000 in
def PresentedPair.chartIsogeny (P : PresentedPair e) (hi : Function.Injective e) :
    HodgeChart.Isogeny (P.C.hodge P.sm hi P.U) (P.D.hodge P.sm' hi P.U') e := by
  let := P.isogeny.additive
  have hf := fun p hp => (P.isogeny.factor p hp).in_chart P.C.chart P.D.chart hi
  have ex := tangent_diagonal P.C.chart P.D.chart hi P.isogeny.linear
  exact
    { action := P.action
      action' := P.action'
      m := fun a => Matrix.diagonal fun i => e i a
      m' := fun a => Matrix.diagonal fun i => e i a
      hC := P.C.chart
      hD := P.D.chart
      label := fun _ _ => Matrix.diagonal_apply_eq _ _
      label' := fun _ _ => Matrix.diagonal_apply_eq _ _
      f := P.isogeny.f
      additive := P.isogeny.additive
      c := ex.choose
      nonzero := tangent_nonzero P.C.chart P.D.chart ex.choose_spec (hf 2 Nat.prime_two)
      tangent := ex.choose_spec
      degree := P.isogeny.degree
      degree_ne := P.isogeny.degree_ne
      kernel := P.isogeny.kernel
      factor := hf }

variable [IsCMField E] [IsGalois ℚ K] {η : K →ₐ[ℚ] ℂ} {S : EmbeddingType E}
    {ψ : K →ₐ[ℚ] L} {h : ℝ}

set_option synthInstance.maxHeartbeats 240000 in
set_option maxHeartbeats 2100000 in
def PresentedPair.eigenModel (P : PresentedPair (fun i => ψ.comp (typeLabel η S i)))
    (ρ : E →ₐ[ℚ] K) : EigenModel η S := by
  have hi := label_comp_injective (typeLabel_injective η S) ψ
  let u := P.chartIsogeny hi
  have hu : ∀ a i j, i ≠ j → u.m a i j = 0 := fun _ _ _ h => Matrix.diagonal_apply_ne _ h
  have hv : ∀ a i j, i ≠ j → u.m' a i j = 0 := fun _ _ _ h => Matrix.diagonal_apply_ne _ h
  exact
    { L := L, φ := ψ, splits := ρ
      C := P.C.hodge P.sm hi P.U, D := P.D.hodge P.sm' hi P.U'
      pair := P.C.paired P.D P.sm P.sm' hi P.U P.U'
      isogeny := u, eigen := hu, eigen' := hv
      primitive := P.C.primitive, primitive' := P.D.primitive
      hodge := integral_of_line _ _ P.C.stable P.line
      hodge' := integral_of_line _ _ P.D.stable P.line' }

set_option synthInstance.maxHeartbeats 260000 in
set_option maxHeartbeats 2900000 in
theorem PresentedPair.compatible {σ₀ : L →+* ℂ}
    {P : PresentedPair (fun i => ψ.comp (typeLabel η S i))}
    (hp : P.PolarizedFamily σ₀) (ρ : E →ₐ[ℚ] K)
    (hσ : ∀ x, σ₀ (ψ x) = η x) : (P.eigenModel ρ).model.Compatible := by
  have hi := label_comp_injective (typeLabel_injective η S) ψ
  obtain ⟨J,hJ,N,hN,hL⟩ := hp
  refine ⟨(P.eigenModel ρ).eigenchart,σ₀,hσ,J,hJ,N,hN.1,hN.2.1,P.Λ σ₀,P.U σ₀,P.U' σ₀,
    (P.C.metrics hi P.U).datum σ₀,(P.D.metrics hi P.U').datum σ₀,?_⟩
  intro σ s hs
  exact ⟨P.Λ σ,P.U σ,P.U' σ,(P.C.metrics hi P.U).datum σ,
    (P.D.metrics hi P.U').datum σ,hL σ s hs⟩

set_option maxHeartbeats 1400000 in
theorem PolarizedHeight.compatible_model (hh : PolarizedHeight η S h) :
    ∃ B : CMModel η S, B.C.height = h ∧ B.Compatible := by
  obtain ⟨ρ,T,hT,hF,ξ,τ,P,hτ,hP,hp⟩ := hh
  exact ⟨(P.eigenModel ρ).model,hP.symm,PresentedPair.compatible hp ρ hτ⟩

theorem DualHeight.compatible_model (hh : DualHeight η S h)
    (lift : CMExponential.SimultaneousTransport) :
    ∃ B : CMModel η S, B.C.height = h ∧ B.Compatible :=
  (hh.polarized_pair lift).compatible_model

end Colmez
