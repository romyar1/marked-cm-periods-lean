import ColmezArithmetic.SeparationWeilLineOrbit
import ColmezArithmetic.SeparationWeilSectionRank
import ColmezArithmetic.SeparationWeilDescent
import ColmezArithmetic.SeparationWeilCartesian

/-!
# Descent of the signed class with the marked CM group

The signed section determines the whole geometric section space. Its
class has countable orbit. Cartier descent therefore works over one
finite extension of the field of definition of the marked group. The
group comparison itself is obtained by factoring the original Cartesian
square and agrees with the factorization in the Cartier argument.
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField New New.Space New.Variety
open New.CartierDescent New.ModelDescent
open scoped Classical
namespace Colmez
variable {E : Type} [Field E] [CMType E] [WeilData E]
    {Q : Over (Spec (.of ℂ))} [IsAbelianScheme Q] [ModuleObj (𝓞 E) Q]
    {v : Uniformisation Q (InfinitePlace E × Unit → ℂ)}
    {K : IntermediateField ℚ ℂ} [NumberField K]
    {X : Over (Spec (.of K))} [IsAbelianScheme X] [ModuleObj (𝓞 E) X]
    {p : (Over.map (specMap K.val.toRingHom)).obj Q ⟶ X}
    {I : Type} {L : LineBundle Q.left I} {J : Type} [Finite J] {N : LineBundle Q.left J}

set_option maxHeartbeats 1700000 in
theorem SignedLine.descend [Finite I] (S : SignedLine v L) (lat : v.lattice = realLattice E Unit)
    (emb : N.IsProjEmbedding Q.hom) (par : N.picClass.ParallelogramLaw)
    (hp : IsGroupBaseChange (R := 𝓞 E) _ p) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (inc : K ≤ F),
      let Y := (Over.pullback (specMap (IntermediateField.inclusion inc).toRingHom)).obj X
      ∃ (T : Type) (M : LineBundle Y.left T)
        (q : (Over.map (specMap F.val.toRingHom)).obj Q ⟶ Y),
        IsGroupBaseChange (R := 𝓞 E) _ q ∧
        q.left ≫ pullback.fst X.hom (specMap (IntermediateField.inclusion inc).toRingHom) = p.left ∧
        (M.pull q.left).picClass = L.picClass := by
  obtain ⟨G,t,ht,aut,read⟩ := S.reading
  have dim := SignedLine.spans lat G t aut read
  have orb := S.countable lat emb par hp
  let _ : Q.left.Over (Spec (CommRingCat.of ℂ)) := ⟨Q.hom⟩
  obtain ⟨F,hF,inc,T,M,r,h₁,h₂,cls⟩ :=
    exists_lineBundle_descent_of_dim_one_countable_orbit X p hp.isPullback rfl L t ht dim orb
  let f := specMap (IntermediateField.inclusion inc).toRingHom
  have fac : specMap F.val.toRingHom ≫ f = specMap K.val.toRingHom := by
    rw [← Spec.map_comp]
    rfl
  obtain ⟨q,hq,hqp⟩ := factor_linear_base_change (specMap F.val.toRingHom) f fac hp
  have he : q.left = r := by
    apply pullback.hom_ext
    · exact hqp.trans h₁.symm
    · exact q.w.trans h₂.symm
  refine ⟨F,hF,inc,T,M,q,hq,hqp,?_⟩
  rwa [he]

def SignedModel (E : Type) [Field E] [CMType E] [WeilData E] : Prop :=
  ∃ (A : Over (Spec (.of ℂ))) (_ : IsAbelianScheme A) (_ : ModuleObj (𝓞 E) A)
    (J : Type) (_ : Finite J) (N : LineBundle A.left J)
    (u : Uniformisation A (InfinitePlace E × Unit → ℂ)),
    N.IsProjEmbedding A.hom ∧ N.picClass.ParallelogramLaw ∧
    SmoothOfRelativeDimension (Fintype.card (InfinitePlace E)) A.hom ∧
    (∀ (a : 𝓞 E) z, u.expMap (fun i => Φ i.1 (a : E) * z i) = a • u.expMap z) ∧
    u.lattice = realLattice E Unit ∧
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (X : Over (Spec (.of K)))
      (_ : IsAbelianScheme X) (_ : ModuleObj (𝓞 E) X)
      (p : (Over.map (specMap K.val.toRingHom)).obj A ⟶ X)
      (I : Type) (M : LineBundle X.left I),
      IsGroupBaseChange (R := 𝓞 E) _ p ∧
      SmoothOfRelativeDimension (Fintype.card (InfinitePlace E)) X.hom ∧
      M.picClass.ParallelogramLaw ∧
      ∃ (R : Type) (_ : Fintype R) (L : LineBundle A.left R),
        SignedLine u L ∧ (M.pull p.left).picClass = L.picClass

set_option maxHeartbeats 2400000 in
theorem ProjectiveTorus.signed_model (h : ProjectiveTorus E) : SignedModel E := by
  obtain ⟨A,_,_,J,_,N,u,emb,par,dim,act,lat,K,_,X,_,_,p,hp,_⟩ := h.descend
  obtain ⟨R,_,L,S⟩ := exists_signedLine u lat emb par act
  obtain ⟨F,hF,inc,T,M,q,hq,_,cls⟩ := S.descend lat emb par hp
  have : IsSchemeTheoreticallyDominant (specMap F.val.toRingHom) :=
    isSchemeTheoreticallyDominant_specMap _ F.val.injective
  have hpar : M.picClass.ParallelogramLaw := by
    apply Vacuum.Change.symmetric_of_marked F.val.injective hq
    rw [Pic.pull_picClass,cls]
    exact S.parallelogram
  exact ⟨A,inferInstance,inferInstance,J,inferInstance,N,u,emb,par,dim,act,lat,
    F,hF,_,inferInstance,inferInstance,q,T,M,hq,relativeDimension_of_complex_fibre _ hq.isPullback dim,
    hpar,R,inferInstance,L,S,cls⟩

end Colmez
