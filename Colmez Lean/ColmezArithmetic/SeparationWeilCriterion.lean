import ColmezArithmetic.SeparationWeilGlobal
import ColmezArithmetic.SeparationWeilLineDescent

/-!
# The local good reduction input to the geometric construction

The criterion concerns one order-linear variety at a time. The
projective system, dimension and analytic lattice are specified on
its given complex fibre. No integral model or line extension is used
in its hypotheses.
-/
noncomputable section
open New New.Space New.Variety New.ModelDescent NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez

def CompleteCriterion (E : Type) [Field E] [CMType E] [WeilData E] : Prop :=
  ∀ {A : Over (Spec (of ℂ))} [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    {u : Uniformisation A (InfinitePlace E × Unit → ℂ)}
    {K : IntermediateField ℚ ℂ} [NumberField K]
    {X : Over (Spec (of K))} [IsAbelianScheme X] [ModuleObj (𝓞 E) X]
    {p : (Over.map (specMap K.val.toRingHom)).obj A ⟶ X}
    {J : Type} [Finite J] {N : LineBundle A.left J},
    N.IsProjEmbedding A.hom → u.lattice = realLattice E Unit →
    (∀ (a : 𝓞 E) z, u.expMap (fun i => Φ i.1 (a : E) * z i) = a • u.expMap z) →
    IsGroupBaseChange (R := 𝓞 E) _ p →
    SmoothOfRelativeDimension (Fintype.card (InfinitePlace E)) X.hom →
    ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), HasCompleteGoodModelAt X v

variable {E : Type} [Field E] [CMType E] [WeilData E]

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 2100000 in
theorem SignedModel.integral (h : SignedModel E) (good : CompleteCriterion E) :
    IntegralSignedModel E := by
  obtain ⟨Q,_,_,J,_,N,v,emb,par,dim,act,lat,K,_,X,_,_,p,I,M,hp,dimX,parM,R,_,L,S,cls⟩ := h
  have T := integralFibre_of_completed hp dim parM (good emb lat act hp dimX)
  rw [cls] at T
  exact ⟨Q,inferInstance,inferInstance,J,inferInstance,N,v,R,inferInstance,L,emb,par,dim,
    act,lat,S,T⟩

end Colmez
