import ColmezArithmetic.SeesawFiniteProjection
import ColmezArithmetic.SeesawTriple

/-!
# Equivariance of a shifted zero term from finite matrix data

The constant-term transformation law supplies the determinant
factor. The translation passes through the Weil operator if its
vector is fixed. This reduces equivariance to a block identity,
the action on the isotropic frame, and a character comparison.
-/
noncomputable section
open New New.Space New.Seesaw New.WeilData New.stdLattice NumberField Matrix
open scoped Classical
namespace Colmez.Seesaw

variable {E n m p : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    {s : n → ℤˣ} {s₀ : m → ℤˣ} {V : Space E n s} {W : Space E m s₀}
    (D : V.Splitting W p) (τ : n → 𝔸f E) (g : G E s) (g₀ : G E s₀) (c c₀ : ℂ)

def FrameAction : Prop :=
  g.2 *ᵥ τ = τ ∧ D.iCoord * (g.adeleMatrix * D.iAdelic) = g₀.adeleMatrix ∧
    ∃ (A : Matrix p p (𝔸 E)) (d : (𝔸 E)ˣ),
      D.ActsOnFrame g A ∧ A.det = d.val ∧ c * (chiAdelic d)⁻¹ = c₀

theorem finiteProjection_omega (hg : g.1 = 1)
    (hi : D.iCoord * (g.adeleMatrix * D.iAdelic) = g₀.adeleMatrix)
    {A : Matrix p p (𝔸 E)} (hk : D.ActsOnFrame g A)
    {d : (𝔸 E)ˣ} (hd : A.det = d.val) (f : 𝒮 V) :
    finiteProjection D (V.ω g f) = (chiAdelic d)⁻¹ • W.ω g₀ (finiteProjection D f) := by
  have he : g = (1,g.2) := Prod.ext hg rfl
  rw [he] at hi hk ⊢
  simp [finiteProjection,adaptedProjection,insertZero,
    ← D.zeroTerm_omega g₀ hi hk d hd,omega_integrated]

theorem translatedProjection_action (hg : g.1 = 1) (h : FrameAction D τ g g₀ c c₀) (f : 𝒮 V) :
    translatedProjection D τ (c • V.ω g f) = c₀ • W.ω g₀ (translatedProjection D τ f) := by
  obtain ⟨hτ,hi,A,d,hk,hd,hc⟩ := h
  have hcomm := V.omega_finHeisenbergOp g τ f
  rw [hτ] at hcomm
  rw [map_smul]
  change c • finiteProjection D (V.finHeisenbergOp τ (V.ω g f)) = _
  rw [← hcomm,finiteProjection_omega D g g₀ hg hi hk hd,smul_smul,hc]
  rfl

end Colmez.Seesaw
