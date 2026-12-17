import ColmezArithmetic.StageThetaEntry
import ColmezArithmetic.TerminalBasisGauge

/-!
# Terminal restriction at an integral output point

The final gauge on the smaller block is the identity. Only the last
coordinate of the enlarged block has to be changed.
-/
noncomputable section
open New New.Space New.IsSplitLevel NumberField SharedLean.CM Matrix
open scoped Classical Matrix
namespace Colmez.Terminal
variable {I n R F : Type} [Fintype n] [DecidableEq n] [Fintype R] [DecidableEq R]
    [Field F] (i : n ⊕ Unit ≃ R) (t : I → Fˣ)

def oneBlock (a : I) : GL R F := diagGL fun r => if r = i (.inr ()) then t a else 1

omit [Fintype n] in
theorem one_block (a : I) :
    (oneBlock i t a).val =
      New.GL.blockScalar (fun _ : I => i) (fun _ => 1) (fun b => (t b).val) a := by
  ext p q
  obtain ⟨p,rfl⟩ := i.surjective p
  obtain ⟨q,rfl⟩ := i.surjective q
  cases p <;> cases q <;>
    simp [oneBlock,coe_diagGL,New.GL.blockScalar,diagonal_apply,Matrix.one_apply]

end Colmez.Terminal

namespace Colmez.ChosenBottom.Stage
open Scales Terminal
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    [WeilData s.L] [Fact l.N.Prime] (ι : ℂ ≃+* PadicAlgCl l.N)
    [Λ : IsSplitLevel (weightPlaces s.L ι) l.N]
    (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ : B.L →+* ℂ) (c : ℕ → ℂ) (T₀ : s.Tensor hx l hc M B g σ c)
    {Z : Type} [Fintype Z] (w : Z → ℂ) (d : Z → ∀ r, (s.arrowSpace r).finitePart)

def lastGauge := oneBlock (s.lastRow hx)
  (fun j => Terminal.lastUnit (ι.toRingHom.comp (New.Φ j)) (s.branch hx l hc).restrictionFactor)

omit [WeilData s.L] Λ in
theorem lastGauge_block : s.blockCondition hx l hc ι 1 (s.lastGauge hx l hc ι) :=
  fun i => one_block (s.lastRow hx)
    (fun j => Terminal.lastUnit (ι.toRingHom.comp (New.Φ j)) (s.branch hx l hc).restrictionFactor) i

set_option maxHeartbeats 1400000 in
theorem ordinary_entry (φ : s.Source hx l hc) (p : s.Points) (ha : ArchSize a.Q x)
    (hφ : φ ∈ s.traceSource hx l hc (s.action hx l hc))
    (he : s.analyticTensor hx l hc M B g σ c T₀ = s.translatedSum hx l hc w d)
    (hw : Terminal.ClassSum l.N (m x / 2) s.f (b a.Q x)
      (s.rawRead hx l hc ι M B g σ w d φ p (s.lastGauge hx l hc ι)))
    (q : s.Output hx) :
    Nonempty (DirectExpansion l.N (m x / 2) s.f (b a.Q x)
      (ι (s.integral hx l hc M B g σ c T₀ φ p q))) := by
  have ht := s.integral_adapted hx l hc ι M B g σ c T₀ w d φ p 1 (s.lastGauge hx l hc ι)
    B ha hφ he (s.lastGauge_block hx l hc ι) hw q
  rw [map_one,one_mulVec] at ht
  exact s.adapted_direct hx l hc M B ht

end Colmez.ChosenBottom.Stage
