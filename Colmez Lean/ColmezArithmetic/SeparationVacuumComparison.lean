import ColmezArithmetic.SeparationVacuumMoves

/-!
# A primitive integral section with division pullback laws

The same chart data give both transported rational germs and
algebraicity of every translated and moved jet. The degree formula
on an arbitrary integral basis supplies the mean norm.
-/

noncomputable section
open New New.Space NumberField SharedLean.CM Real
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Vacuum
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    [W : WeilData s.L] (σ₀ : B.L →+* ℂ) (c : (B.L →+* ℂ) → ℂ) (D : Finset a.F)

def DivisionSection : Prop :=
  ∃ (H : IntegralSection B.C.A) (b : (B.L →+* ℂ) → ℝ) (C₀ : H.Chart σ₀ s.L),
    MeanControl x B.n (Arch.mean b) B.C.height ∧
    C₀.Reading (c σ₀) (b σ₀) ∧
    ∀ ρ : ℂ ≃+* ℂ, ∃ T : Tate s.L ρ, (∃ t ∈ D, T.t = algebraMap a.F s.L t) ∧
      let _ := T.weil s.units_for_tate
      let σ := (ρ : ℂ →+* ℂ).comp σ₀
      ∃ C : H.Chart σ (Fibre s.L ρ), C.MetricReading (c σ) (b σ) ∧
        C₀.DivisionLaw ρ C (s.direction M B g σ₀) (s.direction M B g σ)

variable (h : s.DivisionSection M B g σ₀ c D)
include h

theorem primitive_of_division : s.PrimitiveSection M B g σ₀ c D := by
  obtain ⟨H,b,C₀,hd,h₀,hT⟩ := h
  refine ⟨H,b,C₀,hd,h₀,fun ρ => ?_⟩
  obtain ⟨T,ht,C,hc,hg⟩ := hT ρ
  let W' := T.weil s.units_for_tate
  exact ⟨T,ht,C,hc,C₀.rational_of_division ρ C _ _ hg⟩

theorem division_algebraic (z : 𝔸f s.L) :
    DefinedOver algebraics ((stdSpace s.L Unit).jetSeriesPi (s.direction M B g σ₀)
      (primitive s.L (c σ₀) z)) := by
  obtain ⟨H,b,C₀,_,h₀,hT⟩ := h
  obtain ⟨T,_,C,_,hg⟩ := hT (RingEquiv.refl ℂ)
  let W' := T.weil s.units_for_tate
  exact C₀.algebraic _ C _ _ hg h₀ z

theorem division_moved {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    (V : Space s.L n ε) [V.IsStd] (k : Gf s.L n) (z : n → 𝔸f s.L) :
    DefinedOver algebraics (V.jetSeriesPi (s.direction M B g σ₀)
      (V.finHeisenbergOp z (V.ω (1,k) (c σ₀ ^ Fintype.card n • V.vacElem)))) :=
  Vacuum.moved_algebraic V _ (s.division_algebraic M B g σ₀ c D h) k z

end Colmez.ChosenBottom.Stage
