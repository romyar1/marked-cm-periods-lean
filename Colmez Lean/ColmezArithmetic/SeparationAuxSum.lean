import ColmezArithmetic.SeparationAuxStep

/-!
# Class sums from one expansion in the original complex fibre

The input identity is used only at the distinguished embedding.
Conjugating the scalar coefficients and transporting the original
vacuum translates give all the expansions with their Schur bounds.
The intermediate Weyl vectors are defined by the upper kernels.
-/

noncomputable section
open New New.Space NumberField SharedLean.CM Real Matrix Finset
open scoped Classical Matrix
namespace Colmez.ChosenBottom.Stage
open Scales
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (d : s.LevelsData l) (b₀ : s.Branch hx l)
    [WeilData s.L] {𝔪 : Modulus s.L} (u : Auxiliary 𝔪 (m x))
    (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (A : CMModel (ω.comp j) S) (D : Budget a) (v : (B.L →+* ℂ) → ℝ)

attribute [local instance] LevelsData.classes
local instance (l : s.Levels) : NeZero l.N := ⟨l.terminal.prime.ne_zero⟩

/-- The representatives at adjacent edges may be changed by the
gluing term. Each edge sees one displacement and one pair of classes. -/
structure Route where
  δ : ∀ r, Cells x r → 𝔸f s.L
  left : ∀ r, Gf s.L (Rows x r)
  right : ∀ r, Gf s.L (Rows x (r + 1))

def iterate (σ₀ : B.L →+* ℂ) (c : ℕ → ℂ) (U : s.Route)
    (ξ : s.Input hx 0 → ℂ) : ∀ r, s.Input hx r → ℂ
  | 0 => ξ
  | r + 1 => if hr : r < m x then
      s.advance hx l d b₀ u M B g σ₀ r hr (c r) (U.δ r) (U.left r) (U.right r)
        (iterate σ₀ c U ξ r)
    else 0

variable {n : ℕ} (y : Fin n → s.Points → s.Output hx → B.L)
    (σ₀ : B.L →+* ℂ) (c : ℕ → ℂ)

/-- A class expansion before all conjugations. The source and the
external coefficients are estimated separately from the lifted jets. -/
structure Formula (i : Fin n) where
  Z : Type
  [external : Fintype Z]
  ψ : Z → ℂ
  route : s.Points → s.Summands hx l d Z → s.Route
  source : s.Points → s.Summands hx l d Z → s.Input hx 0 → ℂ
  identity : ∀ p, σ₀ ∘ y i p = ∑ t : s.Summands hx l d Z,
    ψ t.1 • s.term hx l b₀ (RingHom.id ℂ)
      (s.iterate hx l d b₀ u M B g σ₀ c (route p t) (source p t) (s.diagram hx).m)
  coefficients : ∀ ρ : ℂ ≃+* ℂ, (∑ z, ‖ρ (ψ z)‖) ≤
    ((l.p₀ * l.p₁ : ℕ) : ℝ) ^ (3 * s.f * m x * rankMax x ^ 2)
  short : ∀ (ρ : ℂ ≃+* ℂ) p t, weylNormSq (ρ ∘ source p t) ≤ s.rawShort

attribute [local instance] Formula.external

/-- The transport is independent of the particular column, the
argument of the image and every summation index. -/
def Transports : Prop :=
  ∀ σ : B.L →+* ℂ, ∃ ρ : ℂ ≃+* ℂ, (ρ : ℂ →+* ℂ).comp σ₀ = σ ∧
    ∀ r < m x, Nonempty (s.JetTransport M B g σ₀ σ ρ r (c r) (v σ))

set_option maxHeartbeats 800000 in
theorem classSum_of_formula (ht : s.Transports M B g v σ₀ c)
    {i : Fin n} (e : s.Formula hx l d b₀ u M B g y σ₀ c i) (σ : B.L →+* ℂ) :
    Nonempty (s.ClassSum hx l d b₀ M B g A D v y σ i) := by
  obtain ⟨ρ, hρ, ht'⟩ := ht σ
  refine ⟨{
    Z := e.Z
    ρ := ρ
    ψ := ρ ∘ e.ψ
    ξ := fun p t => s.iterate hx l d b₀ u M B g σ₀ c (e.route p t) (e.source p t)
    identity := ?_
    coefficients := e.coefficients ρ
    short := fun p t => e.short ρ p t
    step := ?_ }⟩
  · intro p
    funext k
    have h := congrArg (fun f => ρ (f k)) (e.identity p)
    simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum,
      map_mul] at h ⊢
    rw [← hρ]
    exact h
  · intro p t r hr
    rw [iterate, dite_eq_left hr]
    exact s.advance_bound hx l d b₀ u M B g A D v hr (ht' r hr).some _ _ _ _

end Colmez.ChosenBottom.Stage
