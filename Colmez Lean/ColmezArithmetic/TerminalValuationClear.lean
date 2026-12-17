import ColmezArithmetic.TerminalValuation

/-!
# Two terminal matrices over a valuation ring

Apply the same colength statement to two lists of forms. The two
matrices can differ, but the change of basis of the tensor form is
shared by the evaluations.
-/
noncomputable section
open New Matrix Finset
open scoped Classical Matrix
namespace Colmez.Terminal
variable {R H I J Z L : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    [AddCommGroup H] [Module R H] [Fintype I] [Fintype J] [Fintype Z] [Field L]
    {r t b f : ℕ} (N : Nat.Primes)
local instance (N : Nat.Primes) : Fact N.val.Prime := ⟨N.property⟩

def Evaluates (φ : R →+* PadicAlgCl N.val) (P Q : Submodule R H) (U : Module.End R H)
    (t f b : ℕ) (A : Matrix Z (Fin r) (PadicAlgCl N.val)) : Prop :=
  ∃ F : (Fin r → R) →ₗ[R] H, (∀ z, F z ∈ Q) ∧ ∀ z, (U ^ t) (F z) ∈ P →
    ∀ i, Nonempty (DirectExpansion N.val t f b ((A *ᵥ (φ ∘ z)) i))

omit [IsDomain R] [ValuationRing R] [Fintype Z] in
theorem evaluation_matrix (φ : R →+* PadicAlgCl N.val) (hφ : ∀ x, ‖φ x‖ ≤ 1)
    {P Q : Submodule R H} {U : Module.End R H} {e : ℕ}
    (h : ColengthDvd Q (P.comap (U ^ t)) ((N.val : R) ^ e))
    {A : Matrix Z (Fin r) (PadicAlgCl N.val)} (ha : Evaluates N φ P Q U t f b A) :
    ∃ C : Matrix (Fin r) (Fin r) (PadicAlgCl N.val),
      Real.exp (-(e * Real.log N.val)) ≤ ‖C.det‖ ∧
      ∀ i j, ‖(A * C) i j‖ ≤ Real.exp (2 * (2 * t * f * b * Real.log N.val)) := by
  obtain ⟨F,hf,he⟩ := ha
  obtain ⟨C,hc,hm⟩ := clear_family φ h hφ F hf
  refine ⟨Cᵀ.map φ,hc,fun i j => ?_⟩
  have hn := (he _ (hm j) i).some.norm_le
  have hp : (N.val : ℝ) ^ (2 * (2*t) * f * b) =
      Real.exp (2 * (2 * t * f * b * Real.log N.val)) := by
    conv_lhs => rw [← Real.exp_log (Nat.cast_pos.mpr N.property.pos),← Real.exp_nat_mul]
    push_cast
    ring_nf
  rw [← hp]
  exact hn

theorem clearing (φ : R →+* PadicAlgCl N.val) (hφ : ∀ x, ‖φ x‖ ≤ 1)
    (P Q : Submodule R H) (U : Module.End R H) (hU : ∀ z ∈ P, U z ∈ Q)
    (w : I → J → ℕ) (j₀ : J) (u : I → Q →ₗ[R] R)
    (hh : ∀ z : Q, (∀ i, (N.val : R) ^ w i j₀ ∣ u i z) → (z : H) ∈ P)
    {A x : ℕ} (ht : 0 < t) (hA : A ≤ f) (hx : x ≤ Fintype.card J)
    (hw : ∀ i, ∑ j, w i j = A * (x * b))
    (hsym : ∀ j, ∃ e : Equiv.Perm I, ∀ i, w i j = w (e i) j₀)
    (c : L →+* L) (G : Matrix Z Z L) (V : Matrix Z (Fin r) L)
    (he : ∀ ι : L →+* PadicAlgCl N.val, ∃ W : Matrix Z Z L, (W.map c)ᵀ * G * W = G ∧
      Evaluates N φ P Q U t f b ((W * V).map (ι.comp c)) ∧
      Evaluates N φ P Q U t f b ((W * V).map ι)) :
    TerminalClearing c G V N (2 * t * f * b * Real.log N.val)
      (Fintype.card I * (2 * t * f * b * Real.log N.val)) := by
  have hc := weighted_steps P Q U hU (N.val : R) w j₀ u hh ht hA hx hw hsym
  intro ι
  obtain ⟨W,hW,h₁,h₂⟩ := he ι
  obtain ⟨C,hC,hC'⟩ := evaluation_matrix N φ hφ hc h₁
  obtain ⟨D,hD,hD'⟩ := evaluation_matrix N φ hφ hc h₂
  have heq : Fintype.card I * (2 * (t : ℝ) * f * b * Real.log N.val) =
      ((Fintype.card I * (2*t) * f * b : ℕ) : ℝ) * Real.log N.val := by push_cast; ring
  rw [heq]
  exact ⟨W,C,D,hW,hC,hD,hC',hD'⟩

end Colmez.Terminal
