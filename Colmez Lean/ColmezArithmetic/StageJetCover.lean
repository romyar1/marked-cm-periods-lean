import ColmezArithmetic.StageFrameCover
import ColmezArithmetic.StageLocalImage

/-!
# All nonterminal estimates from a common frame over the extension field

The expansion can be chosen after selecting the coordinate, the finite
place and its embedding. The analytic identities for the common frame
are independent of the source forms and the matrix of their images.
-/
noncomputable section
open New New.Space New.Gf NumberField SharedLean.CM Matrix
open scoped Classical Matrix
namespace Colmez.ChosenBottom.Stage
open Scales Terminal
local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    (M : MarkedSplitting ω j τ s.field) (D₀ : Budget a)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    [W : WeilData s.L] (σ : B.L →+* ℂ) (z : ℂ)



open RankChain
variable [Fact l.N.Prime] (T₀ : s.Tensor hx l hc M B g σ (s.tensorPowers z))
    {Y : ℕ → Type} [∀ i, Fintype (Y i)] (v : ∀ i, Y i → s.AuxVector) (w : AuxChoice x Y → ℂ)
local notation "c₀" => s.tensorPowers z
local notation "δ₀" => s.selectedVacua hx l hc c₀ v
local notation "C₀" => s.integral hx l hc M B g σ c₀ T₀

set_option maxHeartbeats 1400000 in
theorem integer_of_cover (ha : ArchSize a.Q x) (hw : ∀ t, IsIntegral ℤ (w t))
    (he : s.analyticTensor hx l hc M B g σ c₀ T₀ = s.translatedSum hx l hc w δ₀)
    (hd : s.DirectIntegral hx l hc M B g σ w δ₀)
    (hr : s.JetCover hx l hc M B g σ z) :
    s.IntegerExtension hx l hc M D₀ B g (s.action hx l hc) σ z C₀ := by
  intro r φ hs hi F hF hn hf hb hφ y hy
  obtain ⟨V,hV⟩ := hr F hF hn hf hb
  let := V.normal
  refine ⟨V,fun Q _ => ?_⟩
  have hp := s.integral_poincare hx l hc M B g σ c₀ T₀ V.model V.σ V.ι hf V.cover φ y hy D₀
    (fun p h ρ u hu i k => s.local_output hx l hc p M V.model V.σ D₀
      (s.direction M B g σ) z ρ (V.ι (y i u k)) (by
        rw [V.cover,hy]
        intro η
        let : PadicPlace p.val := ⟨complexToCp η⟩
        exact s.local_image hx l hc p M B g σ z T₀ v w h hw he (φ i) (hs i).2 u hu k)
      (hV p)) Q
  have hθ := s.thetaRepresentatives_of_poincare M V.model l D₀ _ _ V.σ V.eigen hp
  have hm := s.modelRepresentatives_of_theta M V.model l D₀ _ _ V.σ V.eigen hθ
  have hl := s.lawRepresentatives_of_model M V.model l D₀ _ _ V.σ V.eigen hm
  exact ⟨s.schemeRepresentatives_of_law M V.model l D₀ _ _ V.σ hl,
    ⟨.split (s.integral_lists hx l hc M B g σ c₀ T₀ w δ₀ φ hs ha he hd V.σ V.ι hf V.cover y hy Q)⟩⟩

end Colmez.ChosenBottom.Stage
