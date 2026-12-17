import ColmezArithmetic.SeparationTraceModels
import ColmezArithmetic.CompatibleInduction
import ColmezArithmetic.RectLinks

/-!
# Coherent trace and multiplication pairs

The frames at the two distinguished embeddings retain the actual exponential
maps. Hence their periods support the trace construction for every prime at
once, while their conjugate frames carry the prescribed dualities.
-/
noncomputable section
open New New.Arakelov NumberField SharedLean.CM CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez
attribute [local instance 2000] New.instModuleObjInt
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 300000
variable {E K : Type} [Field E] [NumberField E] [IsCMField E]
    [Field K] [NumberField K] {η : K →ₐ[ℚ] ℂ} {S : EmbeddingType E}

omit [IsCMField E] in
theorem CMModel.Coherent.frames {B : CMModel η S} {σ : B.L →+* ℂ} (h : B.Coherent σ) :
    letI := B.isogeny.action
    ∃ (P : Rect.Frame B.C σ) (Q : Rect.Frame B.D σ), Rect.Family P Q ∧
      Q.u.lattice = (ERH.Colmez.hodgePeriodPairing _).dualSubmodule P.u.lattice ∧
      Nonempty (CMExponential B.C.A (fun i => B.φ.comp (B.τ i)) σ P.u.lattice) := by
  let := B.isogeny.action
  let := B.isogeny.action'
  obtain ⟨J,hJ,N,hn,hp,Λ,U,V,hu,hv,hh⟩ := h
  refine ⟨Rect.Frame.ofExp U hu,Rect.Frame.ofExp V hv,?_,rfl,⟨U⟩⟩
  refine ⟨J,hJ,N,hn,hp,?_⟩
  intro ξ s hs
  obtain ⟨Γ,U',V',hu',hv',he⟩ := hh ξ s hs
  exact ⟨Rect.Frame.ofExp U' hu',Rect.Frame.ofExp V' hv',he⟩

namespace MarkedSplitting
variable [IsGalois ℚ K] {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {τ : E →ₐ[ℚ] K}
    {F : Overfield ((ω.comp j).comp τ)} (M : MarkedSplitting ω j τ F)
    (B : CMModel (ω.comp M.ι) (F.induce S)) (A : CMModel (ω.comp j) S)

theorem trace_families (hB : B.Compatible) (hA : A.Compatible) :
    letI := F.incl.toAlgebra
    ∃ (σB : B.L →+* ℂ) (σA : A.L →+* ℂ)
      (P : Rect.Frame B.C σB) (P' : Rect.Frame B.D σB)
      (Q : Rect.Frame A.C σA) (Q' : Rect.Frame A.D σA),
      Rect.Family P P' ∧ Rect.Family Q Q' ∧
      P'.u.lattice = (ERH.Colmez.hodgePeriodPairing _).dualSubmodule P.u.lattice ∧
      Q'.u.lattice = (ERH.Colmez.hodgePeriodPairing _).dualSubmodule Q.u.lattice ∧
      ∃ r : Fin B.n → Fin A.n, Function.Surjective r ∧
        (∀ i, (B.τ i).comp F.incl = M.incl.comp (A.τ (r i))) ∧
        ∀ p : ℕ, p.Prime → ∃ f u γ, TraceColumn.Pair (B.labelAt σB) (A.labelAt σA) r
          P.u.lattice Q.u.lattice p f u γ := by
  let := F.incl.toAlgebra
  let := B.isogeny.action
  let := A.isogeny.action
  obtain ⟨_,σB,hσB,hb⟩ := hB
  obtain ⟨_,σA,hσA,ha⟩ := hA
  obtain ⟨P,P',hP,hP',⟨U⟩⟩ := hb.frames
  obtain ⟨Q,Q',hQ,hQ',⟨V⟩⟩ := ha.frames
  have hc (x) : σB (B.φ (M.incl x)) = σA (A.φ x) := by
    rw [hσB,hσA]
    exact congrArg ω (AlgHom.congr_fun M.compatible x)
  exact ⟨σB,σA,P,P',Q,Q',hP,hQ,hP',hQ',M.trace_pair B A σB σA hc U V⟩

end MarkedSplitting
end Colmez
