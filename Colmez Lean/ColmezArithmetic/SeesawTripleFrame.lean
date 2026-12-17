import ColmezArithmetic.SeesawFrameAction

/-!
# The finite frame criterion for a triple of unitary actions

The real component of the joint Hom action is trivial at finite
points. The ratio of the two triple characters is compared with
the determinant on the isotropic block.
-/
noncomputable section
open New New.Space New.Seesaw New.WeilData NumberField Matrix Fintype
open scoped Classical
namespace Colmez.Seesaw

variable {E I J K : Type} [Field E] [CMType E]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    (ε : I → ℤˣ) (η : J → ℤˣ) (ζ : K → ℤˣ)

def jointElement (p : Gf E I) (q : Gf E J) (r : Gf E K) :
    G E (homSigns η (-ε ⊕ᵥ ζ)) :=
  G.onHom ((1,q),G.sum (G.neg (s := ε) (1,p), (1,r)))

theorem jointElement_real (p : Gf E I) (q : Gf E J) (r : Gf E K) :
    (jointElement ε η ζ p q r).1 = 1 := by
  simp [jointElement,G.onHom_eq,G.sum,G.neg,← Pi.one_def,MulEquiv.prodCongr,Prod.mk_one_one]

variable [WeilData E]

def jointCharacter (a b : AutChar E) (p : Gf E I) (q : Gf E J) (r : Gf E K) : ℂ :=
  pairChar (rankTwist a I) (rankTwist a J) (((1,p) : G E ε),((1,q) : G E η)) *
    pairChar (rankTwist b J) (rankTwist b K) (((1,q) : G E η),((1,r) : G E ζ)) *
    pairChar (upsilonU1 ^ card J) (upsilonU1 ^ card I) (((1,q) : G E η),((1,p) : G E ε))

variable {ε η ζ} {ι κ μ A : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
    [Fintype A] [DecidableEq A] {ε' : ι → ℤˣ} {η' : κ → ℤˣ} {ζ' : μ → ℤˣ}
    {V : Space E I ε} {W : Space E J η} {X : Space E K ζ}
    {V' : Space E ι ε'} {W' : Space E κ η'} {X' : Space E μ ζ'}
    (D : (W.hom (flipSum V X)).Splitting (W'.hom (flipSum V' X')) A)
    (τ : (I ⊕ K) × J → 𝔸f E) (a b : AutChar E)
    (p : Gf E I) (q : Gf E J) (r : Gf E K)
    (p' : Gf E ι) (q' : Gf E κ) (r' : Gf E μ)

def TripleFrame : Prop :=
  FrameAction D τ (jointElement ε η ζ p q r) (jointElement ε' η' ζ' p' q' r')
    (jointCharacter ε η ζ a b p q r) (jointCharacter ε' η' ζ' a b p' q' r')

set_option maxHeartbeats 1200000 in
theorem intertwines_of_frame (h : TripleFrame D τ a b p q r p' q' r') :
    TripleIntertwines (translatedProjection D τ) a b p q r p' q' r' := by
  intro f _
  exact translatedProjection_action D τ (jointElement ε η ζ p q r) (jointElement ε' η' ζ' p' q' r')
    (jointCharacter ε η ζ a b p q r) (jointCharacter ε' η' ζ' a b p' q' r') (jointElement_real ε η ζ p q r) h f

end Colmez.Seesaw
