import ColmezArithmetic.StageDirectTensor

/-!
# Pointwise expansion of the direct integral

Transporting the last rank commutes with evaluation. Only the full
tensor is required to be invariant when passing to class tuples.
-/
noncomputable section
open New New.Space New.IsSplitLevel New.Exchange NumberField SharedLean.CM Matrix
open scoped Classical TensorProduct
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
    (σ : B.L →+* ℂ) (d : ∀ r, (s.arrowSpace r).finitePart)

local notation "Pₜ" => weightPlaces s.L ι
local notation "Sₜ" => s.factorHalf hx l hc
local notation "Xₜ" => RowWidth x
local notation "iₜ" => s.rowCompact hx
local notation "gₜ" => s.markedBasis hx l hc ι
local notation "πₜ" => s.markedRep hx l hc ι
local notation "Kₜ" => s.upperEdge hx l hc M B g σ
local notation "Lₜ" => s.thetaEdges hx l hc ι iₜ gₜ M B g σ d



private theorem carry_comm {V W : ℕ → Type}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    [∀ j, AddCommGroup (W j)] [∀ j, Module ℂ (W j)]
    (f : ∀ j, V j →ₗ[ℂ] W j) {t n : ℕ} (h : 2*t = n) (u : V (2*t)) :
    f n (carry V h u) = carry W h (f (2*t) u) := by
  subst n
  rfl

local notation "nₜ" => 2 * (m x / 2)
local notation "Vₜ" => fun r => s.Input hx r → ℂ

def carryValue : (s.Input hx nₜ → ℂ) →ₗ[ℂ] (s.Input hx (s.diagram hx).m → ℂ) :=
  carry Vₜ (s.pairingLength hx)

omit [WeilData s.L] in
set_option maxHeartbeats 950000 in
theorem read_carry (p : s.Points) (φ : s.UpperAt hx (m x / 2)) :
    s.terminalRead hx p φ =
      s.carryValue hx (φ.val (s.terminalPoints hx p nₜ)) := by
  let ev (r : ℕ) : s.upperForms hx r →ₗ[ℂ] (s.Input hx r → ℂ) :=
    (LinearMap.proj (s.terminalPoints hx p r)).comp (s.upperForms hx r).subtype
  have h := carry_comm (W := Vₜ) ev (s.pairingLength hx) φ
  have he : s.terminalPoints hx p (s.diagram hx).m = s.embedLast hx p :=
    Pi.mulSingle_eq_same _ _
  simp only [ev,LinearMap.comp_apply,LinearMap.proj_apply,he] at h
  exact h

abbrev DirectTuples := ∀ i : Fin nₜ, StdClasses ((s.levels hx l hc).L i)

variable {Z : Type} [Fintype Z] (w : Z → ℂ) (D₀ : Z → ∀ r, (s.arrowSpace r).finitePart)

def DirectFixed := LiftSum.Fixed Kₜ (s.directTensor hx l hc ι M B g σ w D₀)

set_option maxHeartbeats 1650000 in
theorem direct_expansion (φ : s.Source hx l hc) (p : s.Points)
    (h : s.DirectFixed hx l hc ι M B g σ w D₀) :
    s.terminalRead hx p (s.directTotal hx l hc ι iₜ gₜ M B g σ w D₀ φ) =
      ∑ c : s.DirectTuples hx l hc, ∑ z, w z • s.carryValue hx
        (LiftSum.path Kₜ (s.directEdge hx l hc ι M B g σ (D₀ z))
          (s.afterUp hx l hc ι φ).val (LiftSum.points c (s.terminalPoints hx p)) nₜ) := by
  rw [s.direct_tensor_eval, s.read_carry]
  exact LiftSum.expand_tensor Kₜ (φ := (s.afterUp hx l hc ι φ).val) (ψ := w)
    (f := fun z => s.directEdge hx l hc ι M B g σ (D₀ z)) (r := nₜ)
    h (s.carryValue hx) (fun i _ => s.free hx l hc i)
    (s.afterUp hx l hc ι φ).prop (s.terminalPoints hx p)

end Colmez.ChosenBottom.Stage
