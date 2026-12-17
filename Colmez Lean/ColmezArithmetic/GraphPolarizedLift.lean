import ColmezArithmetic.GraphPolarized
import ColmezArithmetic.GraphGenericExtension
import New.Derivatives.Vacuum.FramePullHom

/-!
# Simultaneous descent of the class and the polarization

The comparison isomorphism has identity lift on the two uniformizing
spaces. The Riemann form, and hence its representation by the Hodge
pairing, is unchanged on extending the integral model.
-/
noncomputable section
open New New.Arakelov New.Variety New.Space CategoryTheory AlgebraicGeometry
open CommRingCat NumberField ERH.VacuumDescent.CubicalFibreModel
namespace Colmez.CMExponential
open Colmez.Graph Vacuum.Refinement
variable {n : ℕ} {E L T : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    [Field T] [NumberField T] {e : Fin n → E →ₐ[ℚ] L}
    {Λ : Submodule ℤ (Fin n → ℂ)}
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]
    {rep : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ)}

set_option maxHeartbeats 1600000 in
theorem RationalFrame.transport {σ : L →+* ℂ} {τ : T →+* ℂ} {U : CMExponential A e σ Λ}
    {X : Over (Spec (of (𝓞 T)))} [IsAbelianScheme X] [ModuleObj (𝓞 E) X]
    {e' : Fin n → E →ₐ[ℚ] T}
    (h : U.RationalFrame rep) (W : CMExponential X e' τ Λ)
    (i : fibre τ X ≅ fibre σ A) (hadd : IsAdditive i.hom)
    (hi : ∀ z, W.fibreMap z ≫ i.hom = U.fibreMap z)
    (p : (generic X).left ⟶ (generic A).left)
    (hp : i.hom.left ≫ (genericProjection σ A).left = (genericProjection τ X).left ≫ p) :
    W.RationalFrame rep := by
  obtain ⟨J,hJ,N,hn,hpar,⟨c,hc⟩,H,χ,D,hd,hs,he⟩ := h
  let F := ContinuousLinearMap.id ℂ (Fin n → ℂ)
  obtain ⟨D',hd',hs'⟩ := exists_frame_pull_hom i.hom W.uniform U.uniform F
    (fun z => (hi z).symm) D hd hs
  refine ⟨J,hJ,N.pull i.hom.left,?_,?_,⟨c.pull p,?_⟩,H.pullForm F,χ ∘ F,D',hd',hs',he⟩
  · simpa only [Over.w] using hn.comp i.hom.left
  · rw [← Pic.pull_picClass]
    intro Y x y
    simp only [Pic.atPoint,← Pic.pull_comp,← Over.comp_left,AddMonObj.add_comp,
      AddGrpObj.sub_comp,AddMonObj.zero_comp]
    exact hpar (x ≫ i.hom) (y ≫ i.hom)
  · rw [← Pic.pull_picClass,hc,← Pic.pull_comp,hp,Pic.pull_comp]

set_option maxHeartbeats 1600000 in
theorem RationalFrame.baseChange (φ : L →+* T) (σ : T →+* ℂ)
    {U : CMExponential A e (σ.comp φ) Λ} (h : U.RationalFrame rep) :
    (U.baseChange φ σ).RationalFrame rep := by
  obtain ⟨i,hi,eq⟩ := comparison_iso φ σ A
  exact h.transport (U.baseChange φ σ) i hi (comparison_point φ σ U eq)
    (downGeneric φ A) (comparison_generic φ σ eq)

set_option maxHeartbeats 1500000 in
theorem PolarizationOver.lift {F : IntermediateField ℚ ℂ} [NumberField F] (φ : L →+* F)
    {U : CMExponential A e (F.val.toRingHom.comp φ) Λ}
    {V : CMExponential B e (F.val.toRingHom.comp φ)
      ((ERH.Colmez.hodgePeriodPairing _).dualSubmodule Λ)}
    (h : U.PolarizationOver V F) :
    (U.baseChange φ F.val.toRingHom).PolarizedOver (V.baseChange φ F.val.toRingHom) := by
  obtain ⟨rep,hf,hr⟩ := h
  exact ⟨rep,hf.baseChange φ F.val.toRingHom,hr.lift φ⟩

end Colmez.CMExponential
