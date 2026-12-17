import ColmezArithmetic.CoherentSquare

/-! # Characterization of conjugate duality in terms of the descended class -/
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

attribute [local instance 2000] New.instModuleObjInt

def Lifted (s : ℂ ≃+* ℂ) (M : LineBundle (fibre σ₀ A).left J)
    (a : Uniformisation (fibre σ₀ A) (Fin n → ℂ))
    (b : Uniformisation (fibre σ₀ B) (Fin n → ℂ))
    (d : Uniformisation (fibre σ A) (Fin n → ℂ))
    (t : Uniformisation (fibre σ B) (Fin n → ℂ)) : Prop :=
  IsConjDualPair (σ₀ := σ₀.comp (algebraMap (𝓞 L) L))
    (σ := σ.comp (algebraMap (𝓞 L) L)) s M
    (projection σ₀ A) (projection σ₀ B) (projection σ A) (projection σ B) a b d t

theorem Reads.of_lifted (hv : Reads c g u v) (hn : N.IsProjEmbedding (fibre σ₀ A).hom)
    (hc : N.picClass = c.pull (genericProjection σ₀ A).left)
    (hs : ∀ z, s (σ₀ z) = σ z) (h : Lifted s N u v x y) : Reads c g x y := by
  obtain ⟨_,_,hf,hk,ef,ek,⟨D⟩⟩ := h
  exact hv.conjugate hn hc hs hf hk ef ek D

theorem Reads.recover [Finite J] (hv : Reads c g u v) (hn : N.IsProjEmbedding (fibre σ₀ A).hom)
    (hp : N.picClass.ParallelogramLaw)
    (hc : N.picClass = c.pull (genericProjection σ₀ A).left)
    (hd : v.lattice = (ERH.Colmez.hodgePeriodPairing _).dualSubmodule u.lattice)
    (hm : SmoothOfRelativeDimension n B.hom)
    (hy : Reads c g x y) (hs : ∀ z, s (σ₀ z) = σ z) : Lifted s N u v x y := by
  obtain ⟨I,hI,M,hM,hq⟩ := CMExponential.projective_complex (fibre σ₀ B)
  have ha := isGroupBaseChange_counit (O := ℤ) (A := A) (New.Arakelov.complexBase σ₀)
  have hb := isGroupBaseChange_counit (O := ℤ) (A := B) (New.Arakelov.complexBase σ₀)
  have h1 := isGroupBaseChange_counit (O := ℤ) (A := A) (New.Arakelov.complexBase σ)
  have h2 := isGroupBaseChange_counit (O := ℤ) (A := B) (New.Arakelov.complexBase σ)
  have he : s.toRingHom.comp (σ₀.comp (algebraMap (𝓞 L) L)) =
      σ.comp (algebraMap (𝓞 L) L) := RingHom.ext (fun z => hs _)
  have hd' : SmoothOfRelativeDimension n (fibre σ₀ B).hom :=
    MorphismProperty.of_isPullback hb.toInt.isPullback hm
  obtain ⟨w,_,hw⟩ := exists_conjDualPair s he ha.toInt hb.toInt h1.toInt h2.toInt u v hd hn hp hM hq hd' x
  exact (hy.unique (hv.of_lifted hn hc hs hw)).symm ▸
    (show Lifted s N u v x w from hw)

end Colmez.Duality
