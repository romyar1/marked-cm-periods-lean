import ColmezArithmetic.SeparationWeilPrepare
import ColmezArithmetic.SeparationWeilGoodData
import ColmezArithmetic.SeparationWeilPreparedPoint

/-!
# Preparing a marked integral fibre for the arithmetic stage
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField SharedLean.CM CategoryTheory
open AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez
section
variable {E K : Type} [Field E] [CMType E] [WeilData E] [Field K] [NumberField K]
    [IsGalois ℚ K] (η : K →ₐ[ℚ] ℂ) (S : EmbeddingType E)

set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 2000000 in
theorem IntegralSignedModel.preparation (h : IntegralSignedModel E)
    (ρ : E →ₐ[ℚ] K) (hrep : ∀ v : InfinitePlace E, (Φ v).toRatAlgHom ∈ S.val) :
    Nonempty (PairedModel.Preparation η S) := by
  obtain ⟨Q,_,_,J,_,N,v,I,_,L,emb,par,_,act,lat,signed,F⟩ := h
  obtain ⟨K',_,_,σ,A,_,_,p,T,M,r,hp,sm,hr,_,_,cls⟩ := F
  exact PairedModel.prepare η S ρ hrep ⟨J,inferInstance,N,emb,par⟩ lat act signed
    (A := A) (σ := σ) ⟨p,hp,T,M,r,hr,cls⟩ sm
end

namespace ChosenBottom.Stage
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ} (s : a.Stage x)
    (M : MarkedSplitting ω j τ s.field) [W : WeilData s.L]

set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 1500000 in
theorem preparation_of_integral (h : IntegralSignedModel s.L) :
    Nonempty (s.WeilPrepared M) :=
  @IntegralSignedModel.preparation s.L M.M (inferInstance : Field s.L) (inferInstance : CMType s.L)
    W _ _ _ (ω.comp M.ι) (s.field.induce S) h M.ρ s.represents

end ChosenBottom.Stage
end Colmez
