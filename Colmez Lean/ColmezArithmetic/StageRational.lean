import ColmezArithmetic.StageShort
import ColmezArithmetic.GoodColumns
import ColmezArithmetic.SeparationVacuumDegree
import ColmezArithmetic.SeparationVacuumTransports

/-!
# A normal field for finitely many columns of a single upper integral

The number field can be enlarged after the choice of the short source
columns. It contains the values of the lift. Only the equality in the
distinguished fibre needs identifying with the integral.
-/
noncomputable section
open New NumberField SharedLean.CM Matrix Module
open scoped Classical Matrix
namespace Colmez.ChosenBottom.Stage
open Scales
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock) (D₀ : Budget a)
    [W : WeilData s.L] (U : Finset a.F)

def CoversFixed (D₀ : Budget a) : Prop :=
  ∀ p : Nat.Primes, p.val ∣ a.Q →
    Local.Fixed.cost (maximalRealSubfield a.F) p.val ≤ D₀.c p.val

abbrev Tensor (σ₀ : B.L →+* ℂ) (c : ℕ → ℂ) :=
  s.UpperTensor hx l (s.levels hx l hc) (s.branch hx l hc) (s.characters hx l hc).u M B g σ₀ c

abbrev integral (σ₀ : B.L →+* ℂ) (c : ℕ → ℂ) (t : s.Tensor hx l hc M B g σ₀ c) :=
  s.upperMap hx l (s.levels hx l hc) (s.branch hx l hc) (s.characters hx l hc).u M B g σ₀ c t

variable {r : ℕ} (φ : Fin r → s.Source hx l hc)

set_option maxHeartbeats 800000 in
structure Realization where
  [normal : IsGalois ℚ B.L]
  σ₀ : B.L →+* ℂ
  c : ℕ → ℂ
  t : s.Tensor hx l hc M B g σ₀ c
  y : Fin r → s.Points → s.Output hx → B.L
  agrees : ∀ i, (fun p => σ₀ ∘ y i p) = s.integral hx l hc M B g σ₀ c t (φ i)
  κ : (B.L →+* ℂ) → ℂ
  scales : c = fun n => κ σ₀ ^ Fintype.card (Cells x n)
  primitive : s.PrimitiveSection M B g σ₀ κ U
  finite : ∀ P : Finset s.Points, Fintype.card (↥P) ≤ r →
    s.PrimitiveRepresentatives M B l D₀ (s.tensor hx P) (evaluationMatrix y P) σ₀
  terminal : ∀ P : Finset s.Points, Fintype.card (↥P) ≤ r →
    Nonempty (s.SourceGauges hx l hc (s.levels hx l hc) M B (conjugateAt σ₀)
      (tensorGram B.L (s.tensor hx P)) (evaluationMatrix y P))

variable (w : s.Realization hx l hc M B g D₀ U φ)

set_option maxHeartbeats 800000 in
theorem realization_formula (i : Fin r) (hs : Short.IsShort s.rawShort (φ i).val) :
    Nonempty (s.Formula hx l (s.levels hx l hc) (s.branch hx l hc) (s.characters hx l hc).u
      M B g w.y w.σ₀ w.c i) := by
  refine ⟨s.formula_of_lift hx l (s.levels hx l hc) (s.branch hx l hc) (s.characters hx l hc).u
    M B g w.σ₀ w.c w.t (fun r _ => s.free hx l hc r) (φ i).val (φ i).property w.y hs.2 ?_⟩
  intro p
  exact congrFun ((w.agrees i).trans (s.upperMap_apply hx l (s.levels hx l hc)
    (s.branch hx l hc) (s.characters hx l hc).u M B g w.σ₀ w.c w.t (φ i))) p

set_option maxHeartbeats 800000 in
def kernel_of_realization (hf : CoversFixed D₀) (hU : DecayRange a U x)
    (hj : W.j = -1 / algebraMap a.F s.L (a.imaginary : a.F))
    (hr : s.fractionKept l * s.dimension hx l (s.levels hx l hc) ≤ (r : ℝ))
    (hs : ∀ i, Short.IsShort s.rawShort (φ i).val)
    (hi : LinearIndependent ℂ (fun i => s.integral hx l hc M B g w.σ₀ w.c w.t (φ i))) :
    s.KernelImages hx l hc (s.levels hx l hc) M B g D₀ := by
  let := w.normal
  obtain ⟨hv, hm⟩ := s.primitive_section M B g w.σ₀ w.κ U w.primitive hj
  have hT := s.transports_of_rankOne M B g w.σ₀ w.κ U hv hU
  rw [← w.scales] at hT
  have he : (fun i p => w.σ₀ ∘ w.y i p) =
      fun i => s.integral hx l hc M B g w.σ₀ w.c w.t (φ i) := funext w.agrees
  refine {
    σ₀ := w.σ₀
    r := r
    y := w.y
    independent := he.symm ▸ hi
    rank := hr
    upper := s.image_count hx l (s.levels hx l hc) (s.branch hx l hc)
      (s.characters hx l hc).u M B g w.σ₀ w.c w.t φ hi
    vacuum := fun σ => Real.log ‖w.κ σ‖
    mean := hm
    scalars := w.c
    transport := hT
    formula := fun i => s.realization_formula hx l hc M B g D₀ U φ w i (hs i)
    finite := ?_
    terminal := w.terminal }
  intro P hP p hp ι
  have ht := s.framedRepresentatives_of_geometry M B l D₀ _ _ _ hf
    (s.geometricRepresentatives_of_primitive M B l D₀ _ _ _ (w.finite P hP))
  obtain ⟨U, hU, h⟩ := ht p hp ι
  refine ⟨U, hU, fun ρ hρ i j => ?_⟩
  obtain ⟨d, e, hq, hd, hg⟩ := h ρ hρ i j
  exact ⟨d, e, hq, fun hp r => s.fixedDisc_of_data M B p ρ e (d.L r) D₀ (hd hp r), hg⟩

end Colmez.ChosenBottom.Stage
