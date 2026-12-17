import ColmezArithmetic.GraphGenericLine
import ColmezArithmetic.GraphRectangular
import New.Derivatives.Vacuum.PolarisationHom

/-!
# A rational projective class and its integral polarization map

Choose the projective class on the generic fibre. Its Riemann form
gives a map to the specified dual torus. One finite field suffices to
realize that map on the integral models.
-/
noncomputable section
open New New.Arakelov New.Variety New.Space CategoryTheory AlgebraicGeometry
open CommRingCat NumberField SharedLean.CM ERH.VacuumDescent.CubicalFibreModel
namespace Colmez.CMExponential
open Colmez.Graph Vacuum.Refinement
variable {n : ℕ} {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    {σ : L →+* ℂ} {e : Fin n → E →ₐ[ℚ] L}
    {Λ : Submodule ℤ (Fin n → ℂ)}
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]
    (U : CMExponential A e σ Λ)
    (V : CMExponential B e σ ((ERH.Colmez.hodgePeriodPairing _).dualSubmodule Λ))

def RationalFrame (rep : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ)) : Prop :=
  ∃ (J : Type) (_ : Finite J) (N : LineBundle (fibre σ A).left J),
    N.IsProjEmbedding (fibre σ A).hom ∧ N.picClass.ParallelogramLaw ∧
    (∃ c : Pic (generic A).left, N.picClass = c.pull (genericProjection σ A).left) ∧
    ∃ (H : RealComplexForm (Fin n → ℂ)) (χ : (Fin n → ℂ) → ℂ)
      (D : AnalyticPowerFrame N (atGeneric (O := ℂ) U.uniform.expMap) 1),
      IsAppellHumbert (L := U.uniform.lattice) H χ ∧
      (∀ l ∈ U.uniform.lattice, ∀ z i,
        D.value (z + l) i = χ l * Complex.exp (H l z + H l l / 2) * D.value z i) ∧
      ∀ a z, ERH.Colmez.hodgePeriodPairing _ (rep a) z = H.riemannForm a z

def PolarizedOver : Prop :=
  ∃ rep : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ), U.RationalFrame rep ∧
    ∃ g : A ⟶ B, IsAdditive g ∧ ∀ a, U.u a ≫ g = V.u (rep a)

def PolarizationOver (F : IntermediateField ℚ ℂ) [NumberField F] : Prop :=
  ∃ rep : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ), U.RationalFrame rep ∧
    U.RectangularOver V rep.toContinuousLinearMap F

set_option maxHeartbeats 1900000 in
theorem polarization_over : OverFinite (U.PolarizationOver V) := by
  obtain ⟨J,hJ,N,hn,hp,hc⟩ := generic_projective_class σ A
  obtain ⟨I,hI,M,hm,hq⟩ := projective_complex (fibre σ B)
  obtain ⟨H,χ,D,rep,g,_,hd,hs,_,_,_,he,hg,hf,_⟩ :=
    exists_polarisationHom U.uniform V.uniform rfl hn hp hm hq
  have hframe : U.RationalFrame rep := ⟨J,hJ,N,hn,hp,hc,H,χ,D,hd,hs,he⟩
  have p := isGroupBaseChange_counit (O := 𝓞 E) (A := A) (New.Arakelov.complexBase σ)
  have q := isGroupBaseChange_counit (O := 𝓞 E) (A := B) (New.Arakelov.complexBase σ)
  obtain ⟨F,hF,h⟩ := Colmez.Graph.integral (A := A) (B := B) U.uniform V.uniform
    (IsGroupBaseChange.forgetAction _ _ p) (IsGroupBaseChange.forgetAction _ _ q) g
  exact ⟨F,hF,fun K _ hl => ⟨rep,hframe,fun φ hφ => ⟨g,hf,h K hl φ hφ⟩⟩⟩

end Colmez.CMExponential
