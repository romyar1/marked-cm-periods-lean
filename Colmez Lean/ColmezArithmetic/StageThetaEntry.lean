import ColmezArithmetic.StageThetaChain
import ColmezArithmetic.StageTerminalBlock

/-!
# Direct class sums give adapted entries of the stage integral

The lifts are evaluated at the actual embedded point before applying
the Weyl restriction. The model used to read the two final bases need
not coincide with the one used to construct the complex integral.
-/
noncomputable section
open New New.Space New.IsSplitLevel New.Exchange NumberField SharedLean.CM Matrix
open scoped Classical Matrix
namespace Colmez.ChosenBottom.Stage
open Scales Terminal RankChain
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    [WeilData s.L] [Fact l.N.Prime] (ι : ℂ ≃+* PadicAlgCl l.N)
    [Λ : IsSplitLevel (weightPlaces s.L ι) l.N]
    (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ : B.L →+* ℂ)
    (c : ℕ → ℂ) (T₀ : s.Tensor hx l hc M B g σ c)
    {Z : Type} [Fintype Z] (w : Z → ℂ) (d : Z → ∀ r, (s.arrowSpace r).finitePart)
    (φ : s.Source hx l hc) (p : s.Points)
    (G : InfinitePlace s.L → GL (EndRows x) (PadicAlgCl l.N))
    (X : InfinitePlace s.L → GL (Rows x (s.diagram hx).m) (PadicAlgCl l.N))

local notation "iₜ" => s.rowCompact hx
local notation "gₜ" => s.markedBasis hx l hc ι

def terminalRead : s.UpperAt hx (m x / 2) →ₗ[ℂ] (s.Input hx (s.diagram hx).m → ℂ) :=
  ((LinearMap.proj (s.embedLast hx p)).comp (s.UpperForm hx).subtype).comp (s.carryUpper hx)

def rawRead : s.Input hx (s.diagram hx).m → PadicAlgCl l.N :=
  weylRep (s.diagram hx).input (s.diagram hx).twist X *ᵥ (ι ∘
    s.terminalRead hx p (s.directTotal hx l hc ι iₜ gₜ M B g σ w d φ))

set_option maxHeartbeats 1450000 in
theorem input_family (ha : ArchSize a.Q x)
    (hφ : φ ∈ s.traceSource hx l hc (s.action hx l hc))
    (he : s.analyticTensor hx l hc M B g σ c T₀ = s.translatedSum hx l hc w d)
    (hw : Terminal.ClassSum l.N (m x / 2) s.f (b a.Q x) (s.rawRead hx l hc ι M B g σ w d φ p X)) :
    Nonempty (DirectFamily l.N (m x / 2) s.f (b a.Q x)
      (weylRep (s.diagram hx).input (s.diagram hx).twist X *ᵥ (ι ∘
        (s.upperLifted hx l hc M B g σ (s.analyticTensor hx l hc M B g σ c T₀) φ).val
          (s.embedLast hx p)))) := by
  rw [he,s.translated_sum hx l hc ι M B g σ w d φ]
  exact ⟨s.family_of_theta hx l hc ι iₜ gₜ M B g σ w d φ ha hφ (s.terminalRead hx p)
    (mulVecLin (weylRep (s.diagram hx).input (s.diagram hx).twist X)) hw⟩

set_option maxHeartbeats 1800000 in
theorem integral_adapted (B' : CMModel (ω.comp M.ι) (s.field.induce S)) (ha : ArchSize a.Q x)
    (hφ : φ ∈ s.traceSource hx l hc (s.action hx l hc))
    (he : s.analyticTensor hx l hc M B g σ c T₀ = s.translatedSum hx l hc w d)
    (hg : s.blockCondition hx l hc ι G X)
    (hw : Terminal.ClassSum l.N (m x / 2) s.f (b a.Q x) (s.rawRead hx l hc ι M B g σ w d φ p X))
    (q : s.Output hx) :
    s.AdaptedEntry hx l hc M B'
      ((weylRep (s.diagram hx).output (s.diagram hx).twist G *ᵥ
        (ι ∘ s.integral hx l hc M B g σ c T₀ φ p)) q) :=
  s.branch_adapted hx l hc ι M B' G X hg _ _ (s.integral_upperLifted hx l hc M B g σ c T₀ φ p)
    (s.input_family hx l hc ι M B g σ c T₀ w d φ p X ha hφ he hw) q

end Colmez.ChosenBottom.Stage
