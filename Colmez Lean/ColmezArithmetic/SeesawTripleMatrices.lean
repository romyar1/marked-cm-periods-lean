import ColmezArithmetic.SeesawTripleCharacter

/-!
# A matrix criterion without Weil characters

A matrix acting on the isotropic frame gives the denominator of
the constant-term transformation rule. Its prescribed determinant
depends only on the three ranks and the three finite points.
-/
noncomputable section
open New New.Space New.Seesaw New.WeilData NumberField Matrix Fintype
open scoped Classical
namespace Colmez.Seesaw

variable {E I J K : Type} [Field E] [CMType E] [WeilData E]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    (ε : I → ℤˣ) (η : J → ℤˣ) (ζ : K → ℤˣ)


variable {ε η ζ} {ι κ μ A : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
    [Fintype A] [DecidableEq A] {ε' : ι → ℤˣ} {η' : κ → ℤˣ} {ζ' : μ → ℤˣ}
    {V : Space E I ε} {W : Space E J η} {X : Space E K ζ}
    {V' : Space E ι ε'} {W' : Space E κ η'} {X' : Space E μ ζ'}
    (D : (W.hom (flipSum V X)).Splitting (W'.hom (flipSum V' X')) A)
    (τ : (I ⊕ K) × J → 𝔸f E) (a b : AutChar E)
    (p : Gf E I) (q : Gf E J) (r : Gf E K)
    (p' : Gf E ι) (q' : Gf E κ) (r' : Gf E μ)
local notation "P" => jointElement ε η ζ p q r
local notation "Q" => jointElement ε' η' ζ' p' q' r'
local notation "d" => frameWeight ε η ζ p q r / frameWeight ε' η' ζ' p' q' r'

def TripleMatrices : Prop :=
  D.iCoord * ((P).adeleMatrix * D.iAdelic) = (Q).adeleMatrix ∧
    ∃ A₀ : Matrix A A (𝔸 E), D.ActsOnFrame P A₀ ∧ A₀.det = (d).val

theorem matrix_action (hp : G.det ((1,p) : G E ε) = G.det ((1,p') : G E ε'))
    (hq : G.det ((1,q) : G E η) = G.det ((1,q') : G E η'))
    (hr : G.det ((1,r) : G E ζ) = G.det ((1,r') : G E ζ'))
    (hτ : (P).2 *ᵥ τ = τ) (h : TripleMatrices D p q r p' q' r') :
    TripleFrame D τ a b p q r p' q' r' := by
  obtain ⟨hi,A₀,hA,hd⟩ := h
  exact ⟨hτ,hi,A₀,Unitary.toUnits (d),hA,hd,joint_compare ε η ζ a b p q r ε' η' ζ' p' q' r' hp hq hr⟩

end Colmez.Seesaw
