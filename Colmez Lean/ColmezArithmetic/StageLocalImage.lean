import ColmezArithmetic.LocalPresentedSpan
import ColmezArithmetic.StageLocalBranch

/-!
# The integral image belongs to the span of translated products

All displacements on an edge belong to one and the same local lattice.
The external coefficients are algebraic integers and the branching
matrix is integral.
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


open SharedLean Submodule
local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable (p : Nat.Primes) [PadicPlace p.val]

local notation "O" => ValuationSubring.toSubring (embValRing (p := p.val))


variable [WeilData s.L] [Fact l.N.Prime]
    (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ : B.L →+* ℂ) (c : ℂ)
    (T₀ : s.Tensor hx l hc M B g σ (s.tensorPowers c))
    {T : ℕ → Type} [∀ i, Fintype (T i)]
    (z : ∀ i, T i → s.AuxVector) (w : AuxChoice x T → ℂ)

local notation "Kₜ" => s.upperEdge hx l hc M B g σ
local notation "Aₜ" => s.localValues hx l hc p.val (s.direction M B g σ) c
local notation "Xₜ" => s.External hx l (AuxChoice x T)
local notation "dₜ" => s.externalShifts hx l hc z
local notation "uₜ" => s.tensorPowers c
local notation "rₜ" => Arch.Restriction.m (s.diagram hx)

set_option maxHeartbeats 2000000 in
theorem local_image (hp : p ≠ s.terminal l) (hw : ∀ t, IsIntegral ℤ (w t))
    (he : s.analyticTensor hx l hc M B g σ uₜ T₀ =
      s.translatedSum hx l hc w (s.selectedVacua hx l hc uₜ z))
    (φ : s.Source hx l hc) (hs : Short.IsShort s.rawShort φ.val)
    (q : s.Points) (hq : q ∈ integralAbove (EndRows x) p.val) (j₀ : s.Output hx) :
    s.integral hx l hc M B g σ uₜ T₀ φ q j₀ ∈ productSpan O Aₜ (m x) := by
  let f := fun t : Xₜ => s.vacua uₜ (dₜ t)
  let ψ := fun t : Xₜ => w t.1
  have ht : s.analyticTensor hx l hc M B g σ uₜ T₀ = LiftSum.weighted rₜ ψ f :=
    he.trans (s.external_weighted hx l hc uₜ z w).symm
  have hf (t : Xₜ) (i : ℕ) (hi : i < rₜ) :
      LiftSum.SpanEntries (p := p.val) Kₜ Aₜ i (f t i) :=
    s.local_vacuum hx l hc p.val c M B g σ (dₜ t) i (by rwa [← (s.grid hx).1])
      (s.externalShifts_local hx l hc z t i p hp)
  have hg : s.terminalPoints hx q rₜ = s.embedLast hx q := Pi.mulSingle_eq_same _ _
  have hv := LiftSum.integrated_of_expansion (φ := φ.val) (p := p.val)
    (T := s.analyticTensor hx l hc M B g σ uₜ T₀) Kₜ Aₜ T₀.fixed ht
    (fun i _ => s.free hx l hc i) φ.prop
    (hs.1 p.val) (fun t => hw t.1) hf (s.terminalPoints hx q)
    (s.embedLast hx q) hg (insert_integral (s.lastRow hx) hq) (m x) (s.grid hx).1
  rw [integral,upperMap_apply]
  exact s.branch_submodule hx l hc p hp (productSpan O Aₜ (m x)) _ hv j₀

end Colmez.ChosenBottom.Stage
