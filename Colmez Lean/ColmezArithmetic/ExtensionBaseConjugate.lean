import ColmezArithmetic.ExtensionBaseUniformDatum
import ColmezArithmetic.ExtensionBaseSeparators
import ColmezArithmetic.ExtensionBaseOtherFibre
import New.Derivatives.Vacuum.FibreDualPeriodData

/-!
# Transporting the two CM exponentials to every embedding

Complex multiplication on one member and its CM conjugate on the other
are adjoint for the period pairing. The conjugation theorem for a pair
of projective complex tori therefore supplies diagonal period matrices
at every embedding. We retain the actual dual lattice in each fibre.
-/
noncomputable section
open New New.Arakelov New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical ComplexConjugate
namespace Colmez.CMExponential
open Vacuum.Refinement
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] {n : ℕ}
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]
    {e : Fin n → E →ₐ[ℚ] L} {σ₀ : L →+* ℂ} {Λ : Submodule ℤ (Fin n → ℂ)}
    (U : CMExponential A e σ₀ Λ)
    (V : CMExponential B e σ₀ ((ERH.Colmez.hodgePeriodPairing _).dualSubmodule Λ))

include U V in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 4500000 in
theorem conjugate_pair_with_data [IsCMField E] (hi : Function.Injective e)
    (sm : SmoothOfRelativeDimension n A.hom) (sm' : SmoothOfRelativeDimension n B.hom)
    {J : Type} [Finite J] {N : LineBundle (fibre σ₀ A).left J}
    (hn : N.IsProjEmbedding (fibre σ₀ A).hom) (hp : N.picClass.ParallelogramLaw)
    (hB : Projective (fibre σ₀ B)) (σ : L →+* ℂ)
    (s : ℂ ≃+* ℂ) (hs : ∀ x, s (σ₀ x) = σ x) :
    ∃ (Γ₀ : Submodule ℤ (Fin n → ℂ)) (U' : CMExponential A e σ Γ₀)
      (V' : CMExponential B e σ ((ERH.Colmez.hodgePeriodPairing _).dualSubmodule Γ₀)),
      letI : ModuleObj ℤ (fibre σ₀ A) := New.instModuleObjInt
      letI : ModuleObj ℤ (fibre σ₀ B) := New.instModuleObjInt
      letI : ModuleObj ℤ (fibre σ A) := New.instModuleObjInt
      letI : ModuleObj ℤ (fibre σ B) := New.instModuleObjInt
      ERH.VacuumDescent.CubicalFibreModel.IsConjDualPair (σ₀ := σ₀.comp (algebraMap (𝓞 L) L)) (σ := σ.comp (algebraMap (𝓞 L) L))
        s N (projection σ₀ A) (projection σ₀ B) (projection σ A) (projection σ B)
        U.uniform V.uniform U'.uniform V'.uniform := by
  obtain ⟨J',_,M,hm,hq⟩ := hB
  obtain ⟨_,z,hz⟩ := diagonal_chart sm hi U.complexType
  obtain ⟨_,z',hz'⟩ := diagonal_chart sm' hi V.complexType
  have hi₁ := PrimitiveEigen.integer_chart (e := e) hz
  have hi₂ := PrimitiveEigen.integer_chart (e := e) hz'
  let p := isGroupBaseChange_counit (O := 𝓞 E) (A := A) (complexBase σ₀)
  let p' := isGroupBaseChange_counit (O := 𝓞 E) (A := B) (complexBase σ₀)
  let q := isGroupBaseChange_counit (O := 𝓞 E) (A := A) (complexBase σ)
  let q' := isGroupBaseChange_counit (O := 𝓞 E) (A := B) (complexBase σ)
  have hs₂ : SmoothOfRelativeDimension n (fibre σ₀ B).hom :=
    MorphismProperty.of_isPullback p'.isPullback sm'
  obtain ⟨u⟩ := uniform_at sm hn σ s hs
  have sep := U.separators V hz hz' hi σ
  let u₀ := U.uniform
  let v₀ := V.uniform
  have data :=
    letI : ModuleObj ℤ A := New.instModuleObjInt
    letI : ModuleObj ℤ B := New.instModuleObjInt
    letI : ModuleObj ℤ (fibre σ₀ A) := New.instModuleObjInt
    letI : ModuleObj ℤ (fibre σ₀ B) := New.instModuleObjInt
    letI : ModuleObj ℤ (fibre σ A) := New.instModuleObjInt
    letI : ModuleObj ℤ (fibre σ B) := New.instModuleObjInt
    exists_diagonal_dual_periodData (σ₀ := σ₀) (σ := σ)
      hi₁ hi₂ s hs p.toInt p'.toInt q.toInt q'.toInt u₀ v₀ rfl
      hn hp hm hq hs₂ u (by
        intro i k hik
        obtain ⟨a,ha,b,hb,c,hc,d,hd,f,hf,m,w,y,τ,τ',χ,
          hc₁,hc₂,hc₃,hc₄,hm₁,hm₂,ht₁,ht₂,hrest⟩ := sep i k hik
        exact ⟨a,ha,b,hb,c,hc,d,hd,f,hf,m,w,y,τ,τ',χ,
          hc₁,hc₂,hc₃,hc₄,hm₁,hm₂,(hasTangentMatrix_iff a hi₁ hi₁ _).mp ht₁,
          (hasTangentMatrix_iff b hi₂ hi₂ _).mp ht₂,hrest⟩)
  obtain ⟨u₁,u₂,κ,κ',t,_,_,ht,hu₁,hu₂,hl,hdual⟩ := data
  obtain ⟨U',hU⟩ := of_uniform_period (v := u₁) hz hu₁ rfl (by simp) (fun _ => by simp)
  obtain ⟨V',hV⟩ := of_uniform_period (v := u₂) hz' hu₂ hl
    (by rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun i _ => ht i)
    (fun _ => by rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]; simp [mul_comm])
  refine ⟨u₁.lattice,U',V',?_⟩
  rw [hU,hV]
  exact hdual

include U V in
set_option maxHeartbeats 1500000 in
theorem conjugate_pair [IsCMField E] (hi : Function.Injective e)
    (sm : SmoothOfRelativeDimension n A.hom) (sm' : SmoothOfRelativeDimension n B.hom)
    (hA : Projective (fibre σ₀ A)) (hB : Projective (fibre σ₀ B)) (σ : L →+* ℂ) :
    ∃ Γ₀ : Submodule ℤ (Fin n → ℂ), Nonempty (CMExponential A e σ Γ₀) ∧
      Nonempty (CMExponential B e σ ((ERH.Colmez.hodgePeriodPairing _).dualSubmodule Γ₀)) := by
  obtain ⟨J,_,N,hn,hp⟩ := hA
  obtain ⟨s,hs⟩ := New.exists_ringEquiv_extend rfl σ₀ σ σ₀.injective σ.injective
  obtain ⟨Γ₀,U',V',_⟩ := U.conjugate_pair_with_data V hi sm sm' hn hp hB σ s hs
  exact ⟨Γ₀,⟨U'⟩,⟨V'⟩⟩

end Colmez.CMExponential
