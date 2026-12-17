import ColmezArithmetic.SeparationSeedAnalyticStage
import ColmezArithmetic.SeparationIntegralLaw

/-!
# The marked bottom section using the model's CM exponentials

Both readings use the same integral section, action and system of
exponentials. Passing to a conjugate CM type only changes the indexing
of the archimedean places.
-/
noncomputable section
open New New.Space New.Arakelov NumberField SharedLean.CM Real CategoryTheory
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Vacuum
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)

def markedAxes : InfinitePlace s.L ≃ Fin B.n :=
  Equiv.ofBijective (s.index M B) (by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
    · intro i j he
      have h := congrArg (fun t => (ω.comp M.ι).comp (B.τ t)) he
      change (ω.comp M.ι).comp (B.τ (s.index M B i)) =
        (ω.comp M.ι).comp (B.τ (s.index M B j)) at h
      rw [s.index_spec,s.index_spec] at h
      have h' := congrArg (fun f : s.L →ₐ[ℚ] ℂ => InfinitePlace.mk f.toRingHom) h
      change InfinitePlace.mk (Φ i) = InfinitePlace.mk (Φ j) at h'
      rwa [New.mk_Φ,New.mk_Φ] at h'
    · have h : 2 * B.n = 2 * Fintype.card (InfinitePlace s.L) :=
        B.size.trans (New.finrank_eq_two_mul_card_infinitePlace s.L)
      rw [Fintype.card_fin]
      omega)

variable [W : WeilData s.L] (σ₀ : B.L →+* ℂ) (c : (B.L →+* ℂ) → ℂ)
    [ModuleObj (𝓞 s.L) B.C.A] {Λ : (B.L →+* ℂ) → Submodule ℤ (Fin B.n → ℂ)}
    (U : ∀ σ, CMExponential B.C.A (fun i => B.φ.comp (B.τ i)) σ (Λ σ))

set_option maxHeartbeats 1100000 in
def ExponentialSection : Prop :=
  (∀ y, σ₀ (B.φ y) = (ω.comp M.ι) y) ∧
  (∀ σ, IsPeriodDatumOn B.C.A B.C.z σ (U σ).u (Λ σ) (Matrix.diagonal (B.C.t σ)) (B.C.κ σ)) ∧
  ∃ (H : IntegralSection B.C.A) (b : (B.L →+* ℂ) → ℝ) (C₀ : H.Chart σ₀ s.L),
    H.bundle.picClass.ParallelogramLaw ∧ H.Adjoint s.L ∧
    MeanControl x B.n (Arch.mean b) B.C.height ∧
    C₀.Reading (c σ₀) (b σ₀) ∧
    C₀.OnAxes (U σ₀) (Equiv.refl _) (s.markedAxes M B) (s.direction M B g σ₀) ∧
    ∀ ρ : ℂ ≃+* ℂ, ∃ (T : Tate s.L ρ) (p : BottomFactor a.F),
      T.t = algebraMap a.F s.L p.t ∧ p.Minimal ∧
      let _ := T.weil s.units_for_tate
      let σ := (ρ : ℂ →+* ℂ).comp σ₀
      ∃ C : H.Chart σ (Fibre s.L ρ), C.MetricReading (c σ) (b σ) ∧
        C.OnAxes (U σ) (places s.L ρ).symm (s.markedAxes M B) (s.direction M B g σ) ∧
        C₀.MarkedDivision ρ C ∧ ∃ k : H.I, Nonempty (C₀.Local k) ∧ Nonempty (C.Local k)

set_option maxHeartbeats 1800000 in
theorem analytic_of_exponential (h : s.ExponentialSection M B g σ₀ c U) :
    s.AnalyticSection M B g σ₀ c := by
  obtain ⟨hσ,hu,H,b,C₀,hs,hr,hd,h₀,hx,hT⟩ := h
  refine ⟨H,b,C₀,hd,h₀,fun ρ => ?_⟩
  obtain ⟨T,p,ht,hp,C,hc,hy,hm,k,⟨D⟩,⟨D'⟩⟩ := hT ρ
  let W' := T.weil s.units_for_tate
  let σ := (ρ : ℂ →+* ℂ).comp σ₀
  have ha (v : InfinitePlace s.L) (z : 𝓞 s.L) :
      σ₀ (B.φ (B.τ (s.index M B v) (z : s.L))) = Φ v z :=
    (hσ _).trans (AlgHom.congr_fun (s.index_spec M B v) (z : s.L))
  refine ⟨T,p,ht,hp,C,hc,C₀.analytic_of_integral B.C ρ C (s.index M B) _ _ hs hr
    ⟨(U σ₀).u,Λ σ₀,hu σ₀,hx⟩ ⟨(U σ).u,Λ σ,hu σ,hy⟩ hm k D D'
    (C₀.covers_of_axes (U σ₀) _ _ _ (s.direction_ne M B g σ₀) hx)
    (C.covers_of_axes (U σ) _ _ _ (s.direction_ne M B g σ) hy)
    (C₀.equivariant_of_axes (U σ₀) _ _ _ (s.direction_ne M B g σ₀) hx ha)
    (C.equivariant_of_axes (U σ) _ _ _ (s.direction_ne M B g σ) hy ?_)⟩
  intro v z
  obtain ⟨w,rfl⟩ := (places s.L ρ).surjective v
  rw [Equiv.symm_apply_apply]
  exact (congrArg ρ (ha w z)).trans (places_apply s.L ρ w (z : Fibre s.L ρ)).symm

theorem level_one_of_exponential (h : s.ExponentialSection M B g σ₀ c U) :
    s.LevelOneSection M B g σ₀ c :=
  s.level_one_of_theta M B g σ₀ c (s.theta_of_analytic M B g σ₀ c
    (s.analytic_of_exponential M B g σ₀ c U h))

theorem bottom_of_exponential (h : s.ExponentialSection M B g σ₀ c U) :
    s.BottomSection M B g σ₀ c :=
  s.bottom_of_analytic M B g σ₀ c (s.analytic_of_exponential M B g σ₀ c U h)

end Colmez.ChosenBottom.Stage
