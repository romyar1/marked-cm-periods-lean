import ColmezArithmetic.StageAdelicRead
import ColmezArithmetic.StageSplitTest
import ColmezArithmetic.StageRepresentatives

/-!
# Both terminal lists at the integral representatives

Choose the translates over the original field of values, then extend
each of the two readings separately to an isomorphism of fields. The
direct expansion at integral points is used only after taking the
specified power of the local operator.
-/
noncomputable section
open New New.Space New.Gf New.IsSplitLevel NumberField SharedLean.CM Matrix
open scoped Classical Matrix
namespace Colmez.ChosenBottom.Stage
open Scales Terminal
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    [W : WeilData s.L] [Fact l.N.Prime] (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ : B.L →+* ℂ) (c : ℕ → ℂ) (T₀ : s.Tensor hx l hc M B g σ c)
    {Z : Type} [Fintype Z] (w : Z → ℂ) (d : Z → ∀ r, (s.arrowSpace r).finitePart)

def DirectIntegral : Prop :=
  ∀ ι : ℂ ≃+* PadicAlgCl l.N,
    letI : PadicPlace l.N := ⟨complexToCp ι⟩
    letI := weight_split ι l.terminal.stageSplit
    s.DirectAt hx l hc ι M B g σ w d

variable {r : ℕ} (φ : Fin r → s.Source hx l hc)
    (hs : ∀ i, φ i ∈ s.traceSource hx l hc (s.action hx l hc) ∧ Short.IsShort s.rawShort (φ i).val)
    (ha : ArchSize a.Q x)
    (he : s.analyticTensor hx l hc M B g σ c T₀ = s.translatedSum hx l hc w d)
    (hw : s.DirectIntegral hx l hc M B g σ w d)
    {L : Type} [Field L] [NumberField L] (σ₀ : L →+* ℂ)

include hs ha he hw in
set_option maxHeartbeats 950000 in
theorem split_values {J : Type} (ρ : L →+* PadicAlgCl l.N) (V : Matrix J (Fin r) L)
    (p : J → s.Points) (k : J → s.Output hx) (hp : ∀ j, p j ∈ integralAbove (EndRows x) l.N)
    (hv : ∀ q i, σ₀ (V q i) = s.integral hx l hc M B g σ c T₀ (φ i) (p q) (k q)) :
    s.SplitReading hx l (s.levels hx l hc) (V.map ρ) := by
  let : Countable L := (Module.finBasis ℚ L).equivFun.toEquiv.countable_iff.2 inferInstance
  obtain ⟨ι,hι⟩ := New.exists_ringEquiv_extend mk_complex_eq_mk_padicAlgCl σ₀ ρ σ₀.injective ρ.injective
  let P : PadicPlace l.N := ⟨complexToCp ι⟩
  let Λ := weight_split ι l.terminal.stageSplit
  have hr := s.reads_values hx l hc ι rfl M B g σ c T₀ w d φ hs ha he (hw ι) ρ V p k hp
    (fun q i => by rw [← hv,hι])
  exact ⟨W,_,inferInstance,inferInstance,ι,P,Λ,s.rowCompact hx 0,s.factorHalf hx l hc,
    s.factorHalf_split hx l hc,rfl,s.level_row hx l hc 0,s.row_level hx l hc ι 0,hr⟩

variable [IsGalois ℚ L] {F : IntermediateField ℚ ℂ} (α : F →ₐ[ℚ] L)
    (hF : galoisClosureC s.L ≤ F) (hα : ∀ x, σ₀ (α x) = x)
    (y : Fin r → s.Points → s.Output hx → F)
    (hy : ∀ i p k, (y i p k : ℂ) = s.integral hx l hc M B g σ c T₀ (φ i) p k)

include hs ha he hw hF hα hy in
set_option maxHeartbeats 1150000 in
theorem integral_lists (Q : Finset s.Points) :
    s.SplitLists hx l (s.levels hx l hc) (conjugateAt σ₀) (tensorGram L (s.tensor hx Q))
      (evaluationMatrix (fun i p k => α (y i p k)) Q) := by
  intro ρ
  obtain ⟨U,p,hU,hp,hV⟩ := s.move_integral hx l hc M B g σ c T₀ σ₀ α hF hα φ y hy Q l.N
  refine ⟨U,hU,?_⟩
  rw [hV]
  have hv (τ : L →+* PadicAlgCl l.N) :=
    s.split_values hx l hc M B g σ c T₀ w d φ hs ha he hw σ₀ τ
      (Matrix.of fun (q : ↥Q × s.Output hx) i => α (y i (p q.1) q.2))
      (fun q => p q.1) Prod.snd (fun q => hp q.1)
      (fun q i => (hα _).trans (hy i _ _))
  exact ⟨hv _,hv _⟩

end Colmez.ChosenBottom.Stage
