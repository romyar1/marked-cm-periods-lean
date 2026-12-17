import ColmezArithmetic.CoherentLifts
import ColmezArithmetic.GraphPolarizedCharts

/-!
# A single presented pair with all its compatible complex fibres

The construction fixes the original pair at the distinguished embedding.
For every other embedding we choose one pair of uniformizations valid
simultaneously for every lift to a complex automorphism.
-/
noncomputable section
open New New.Arakelov New.Variety CategoryTheory AlgebraicGeometry CommRingCat
open NumberField SharedLean.CM
open scoped Classical
namespace Colmez
open Vacuum.Refinement

def CMExponential.SimultaneousTransport : Prop :=
  ∀ {n : ℕ} {E L : Type} [Field E] [NumberField E] [IsCMField E] [Field L] [NumberField L]
    {σ : L →+* ℂ} {e : Fin n → E →ₐ[ℚ] L} {Λ : Submodule ℤ (Fin n → ℂ)}
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]
    (U : CMExponential A e σ Λ)
    (V : CMExponential B e σ ((ERH.Colmez.hodgePeriodPairing _).dualSubmodule Λ)),
    Function.Injective e → U.PolarizedOver V → U.Simultaneous V

attribute [local instance] PresentedPair.abelian PresentedPair.abelian'
  PresentedPair.action PresentedPair.action'

variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] {n : ℕ}
    {e : Fin n → E →ₐ[ℚ] L} {σ₀ : L →+* ℂ}

def PresentedPair.PolarizedFamily (P : PresentedPair e) (σ₀ : L →+* ℂ) : Prop :=
  ∃ (J : Type) (_ : Finite J) (N : LineBundle (fibre σ₀ P.A).left J),
    (P.U σ₀).PolarizingLine (P.U' σ₀) N ∧
    ∀ σ, (P.U σ₀).AllLifts (P.U' σ₀) (P.U σ) (P.U' σ) N

set_option synthInstance.maxHeartbeats 260000 in
set_option maxHeartbeats 2400000 in
theorem PresentedPair.of_simultaneous
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]
    (C : PrimitiveEigen A e) (D : PrimitiveEigen B e)
    {Λ : Submodule ℤ (Fin n → ℂ)} (U : CMExponential A e σ₀ Λ)
    (V : CMExponential B e σ₀ ((ERH.Colmez.hodgePeriodPairing _).dualSubmodule Λ))
    (hp : U.Simultaneous V) (isog : IntegralIsogeny E A B)
    (line : DeRhamLine _ (lieLattice A C.z) C.stable)
    (line' : DeRhamLine _ (lieLattice B D.z) D.stable) :
    ∃ P : PresentedPair e, P.PolarizedFamily σ₀ ∧ faltingsHeight A = faltingsHeight P.A := by
  obtain ⟨J,hJ,N,hN,h₀,hs⟩ := hp
  let Data (σ : L →+* ℂ) := Σ Δ : Submodule ℤ (Fin n → ℂ),
    CMExponential A e σ Δ × CMExponential B e σ ((ERH.Colmez.hodgePeriodPairing _).dualSubmodule Δ)
  let d₀ : Data σ₀ := ⟨Λ,U,V⟩
  have ex (σ : L →+* ℂ) :
      ∃ d : Data σ, (∀ h : σ = σ₀, h ▸ d = d₀) ∧ U.AllLifts V d.2.1 d.2.2 N := by
    by_cases h : σ = σ₀
    · subst σ
      exact ⟨d₀,fun _ => rfl,h₀⟩
    obtain ⟨Δ,X,Y,he⟩ := hs σ h
    exact ⟨⟨Δ,X,Y⟩,fun eq => (h eq).elim,he⟩
  choose d hd hl using ex
  have he : d σ₀ = d₀ := hd σ₀ rfl
  let P : PresentedPair e :=
    { A := A, B := B, sm := U.dimension, sm' := V.dimension, C := C, D := D
      Λ := fun σ => (d σ).1, U := fun σ => (d σ).2.1, U' := fun σ => (d σ).2.2
      isogeny := isog, line := line, line' := line' }
  refine ⟨P,⟨J,hJ,N,?_,?_⟩,rfl⟩
  · change (d σ₀).2.1.PolarizingLine (d σ₀).2.2 N
    rw [he]
    exact hN
  · intro σ
    change (d σ₀).2.1.AllLifts (d σ₀).2.2 (d σ).2.1 (d σ).2.2 N
    rw [he]
    exact hl σ

end Colmez
