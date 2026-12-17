import ColmezArithmetic.GraphPolarized
import ColmezArithmetic.RectCoherent

/-! # A single rational polarization and simultaneous transport of duality -/
noncomputable section
open New New.Arakelov New.Variety New.Space NumberField CategoryTheory AlgebraicGeometry CommRingCat
open SharedLean.CM ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical
namespace Colmez.CMExponential
open Colmez.Graph Vacuum.Refinement
variable {n : ℕ} {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    {σ₀ σ : L →+* ℂ} {e : Fin n → E →ₐ[ℚ] L}
    {Λ Γ : Submodule ℤ (Fin n → ℂ)}
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]
    (U : CMExponential A e σ₀ Λ)
    (V : CMExponential B e σ₀ ((ERH.Colmez.hodgePeriodPairing _).dualSubmodule Λ))
    {J : Type} {N : LineBundle (fibre σ₀ A).left J}
    (X : CMExponential A e σ Γ)
    (Y : CMExponential B e σ ((ERH.Colmez.hodgePeriodPairing _).dualSubmodule Γ))

def PolarizingLine (M : LineBundle (fibre σ₀ A).left J) : Prop :=
  M.IsProjEmbedding (fibre σ₀ A).hom ∧ M.picClass.ParallelogramLaw ∧
    (∃ c : Pic (generic A).left, M.picClass = c.pull (genericProjection σ₀ A).left) ∧
    ∃ (H : RealComplexForm (Fin n → ℂ)) (χ : (Fin n → ℂ) → ℂ)
      (D : AnalyticPowerFrame M (atGeneric (O := ℂ) U.uniform.expMap) 1)
      (rep : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ)),
      IsAppellHumbert (L := U.uniform.lattice) H χ ∧
      (∀ l ∈ U.uniform.lattice, ∀ z i,
        D.value (z + l) i = χ l * Complex.exp (H l z + H l l / 2) * D.value z i) ∧
      (∀ a z, ERH.Colmez.hodgePeriodPairing _ (rep a) z = H.riemannForm a z) ∧
      ∃ g : A ⟶ B, IsAdditive g ∧ ∀ a, U.u a ≫ g = V.u (rep a)

def IsLift (M : LineBundle (fibre σ₀ A).left J) (s : ℂ ≃+* ℂ) : Prop :=
  letI : ModuleObj ℤ (fibre σ₀ A) := New.instModuleObjInt
  letI : ModuleObj ℤ (fibre σ₀ B) := New.instModuleObjInt
  letI : ModuleObj ℤ (fibre σ A) := New.instModuleObjInt
  letI : ModuleObj ℤ (fibre σ B) := New.instModuleObjInt
  IsConjDualPair (σ₀ := σ₀.comp (algebraMap (𝓞 L) L))
    (σ := σ.comp (algebraMap (𝓞 L) L)) s M
    (projection σ₀ A) (projection σ₀ B) (projection σ A) (projection σ B)
    U.uniform V.uniform X.uniform Y.uniform

def AllLifts (M : LineBundle (fibre σ₀ A).left J) : Prop :=
  ∀ s : ℂ ≃+* ℂ, (∀ x, s (σ₀ x) = σ x) → U.IsLift V X Y M s

def Simultaneous : Prop :=
  ∃ (I : Type) (_ : Finite I) (M : LineBundle (fibre σ₀ A).left I),
    U.PolarizingLine V M ∧ U.AllLifts V U V M ∧
      ∀ τ : L →+* ℂ, τ ≠ σ₀ →
        ∃ (Δ : Submodule ℤ (Fin n → ℂ)) (U' : CMExponential A e τ Δ)
          (V' : CMExponential B e τ ((ERH.Colmez.hodgePeriodPairing _).dualSubmodule Δ)),
          U.AllLifts V U' V' M

theorem PolarizedOver.line (h : U.PolarizedOver V) :
    ∃ (I : Type) (_ : Finite I) (M : LineBundle (fibre σ₀ A).left I), U.PolarizingLine V M := by
  obtain ⟨r,⟨I,hI,M,hm,hp,hc,H,χ,D,hd,hs,he⟩,hg⟩ := h
  exact ⟨I,hI,M,hm,hp,hc,H,χ,D,r,hd,hs,he,hg⟩

end Colmez.CMExponential
