import ColmezArithmetic.CoherentReading

/-! # Pulling an integral polarization map along a conjugation square -/
noncomputable section
open New New.Arakelov New.Variety New.Space NumberField CategoryTheory AlgebraicGeometry CommRingCat
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical
namespace Colmez.Duality
open Colmez.Graph Vacuum.Refinement
variable {n : ℕ} {L : Type} [Field L] [NumberField L]
    {σ₀ σ : L →+* ℂ}
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    {c : Pic (generic A).left} {g : A ⟶ B}
    {u : Uniformisation (fibre σ₀ A) (Fin n → ℂ)}
    {v : Uniformisation (fibre σ₀ B) (Fin n → ℂ)}
    {x : Uniformisation (fibre σ A) (Fin n → ℂ)}
    {y w : Uniformisation (fibre σ B) (Fin n → ℂ)}
    {J : Type} {N : LineBundle (fibre σ₀ A).left J}
    {s : ℂ ≃+* ℂ}
    {f : (Over.map (specMap s.toRingHom)).obj (fibre σ A) ⟶ fibre σ₀ A}
    {k : (Over.map (specMap s.toRingHom)).obj (fibre σ B) ⟶ fibre σ₀ B}
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 230000

omit [NumberField L] [IsAbelianScheme A] in
theorem fibre_square (g : A ⟶ B)
    (hf : f.left ≫ (projection σ₀ A).left = (projection σ A).left)
    (hk : k.left ≫ (projection σ₀ B).left = (projection σ B).left) :
    (fibreHom σ g).left ≫ k.left = f.left ≫ (fibreHom σ₀ g).left := by
  have hb := isGroupBaseChange_counit (O := ℤ) (A := B) (New.Arakelov.complexBase σ₀)
  apply hb.isPullback.hom_ext
  · change _ ≫ (projection σ₀ B).left = _ ≫ (projection σ₀ B).left
    rw [Category.assoc,hk,fibreHom_square,Category.assoc,fibreHom_square,← Category.assoc,hf]
  · rw [Category.assoc,Over.w k,Category.assoc,Over.w (fibreHom σ₀ g)]
    change (fibreHom σ g).left ≫ (fibre σ B).hom ≫ specMap s.toRingHom = _
    rw [← Category.assoc,Over.w (fibreHom σ g),Over.w f]
    rfl

attribute [local instance 2000] New.instModuleObjInt

theorem Reads.conjugate (hv : Reads c g u v) (hn : N.IsProjEmbedding (fibre σ₀ A).hom)
    (hc : N.picClass = c.pull (genericProjection σ₀ A).left)
    (hs : ∀ z, s (σ₀ z) = σ z)
    (hf : IsGroupBaseChange (R := ℤ) (specMap s.toRingHom) f)
    (hk : IsGroupBaseChange (R := ℤ) (specMap s.toRingHom) k)
    (ef : f.left ≫ (projection σ₀ A).left = (projection σ A).left)
    (ek : k.left ≫ (projection σ₀ B).left = (projection σ B).left)
    (D : ConjDualData s N f k u v x w) : Reads c g x w := by
  refine ⟨J,conjLine N f,(hn.of_isPullback hf.isPullback).isLinearSystem,
    genericClass_conjugate hc hs ef,D.formD,D.charD,D.frameD,D.repD,D.dataD,D.shiftD,
    D.repD_pairing,?_⟩
  intro z
  have : IsIso (specMap s.toRingHom) := isIso_specMap_ringEquiv s
  obtain ⟨b,hb⟩ := hf.pullSection_surjective (x.expMap z)
  obtain ⟨a,rfl⟩ := u.surjective b
  rw [← D.lamD_lift,← hb,← pullSection_comp_hom hf hk D.lam D.lamD D.lamD_square,
    hv.original hn.isLinearSystem hc D,
    pullSection_comp_hom hf hk _ _ (fibre_square g ef ek)]

end Colmez.Duality
