import ColmezArithmetic.SeesawTripleFrame
import Lib.Weil.DualPair.MixedModel

/-!
# The character comparison for two triples

The two auxiliary characters depend only on the three determinants.
If the determinants are preserved, the change of ranks contributes
a single norm-one idele. This is the determinant required on the
isotropic frame.
-/
noncomputable section
open New New.Space New.Space.Splitting New.Seesaw New.WeilData NumberField Matrix Fintype
open scoped Classical
namespace Colmez.Seesaw

variable {E I J K : Type} [Field E] [CMType E] [WeilData E]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    (ε : I → ℤˣ) (η : J → ℤˣ) (ζ : K → ℤˣ)
    (a b : AutChar E) (p : Gf E I) (q : Gf E J) (r : Gf E K)

def jointWeight (i j k : ℕ) (u v w : unitary (𝔸 E)) : unitary (𝔸 E) :=
  (v ^ (i/2) * (u ^ (j/2))⁻¹) * (w ^ (j/2) * (v ^ (k/2))⁻¹) * (u ^ j * (v ^ i)⁻¹)

def jointBase (u v w : unitary (𝔸 E)) : ℂ :=
  (a.val v * (a.val u : ℂ)⁻¹) * (b.val w * (b.val v : ℂ)⁻¹)

def frameWeight : unitary (𝔸 E) :=
  jointWeight (card I) (card J) (card K) (G.det ((1,p) : G E ε))
    (G.det ((1,q) : G E η)) (G.det ((1,r) : G E ζ))

set_option maxHeartbeats 1050000 in
theorem joint_factor : jointCharacter ε η ζ a b p q r =
    jointBase a b (G.det ((1,p) : G E ε)) (G.det ((1,q) : G E η)) (G.det ((1,r) : G E ζ)) *
    upsilonU1.val (frameWeight ε η ζ p q r) := by
  simp [jointCharacter,jointBase,frameWeight,jointWeight,rankTwist]
  ring

variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] (ε' : X → ℤˣ) (η' : Y → ℤˣ) (ζ' : Z → ℤˣ)
    (p' : Gf E X) (q' : Gf E Y) (r' : Gf E Z)

theorem joint_compare
    (hp : G.det ((1,p) : G E ε) = G.det ((1,p') : G E ε'))
    (hq : G.det ((1,q) : G E η) = G.det ((1,q') : G E η'))
    (hr : G.det ((1,r) : G E ζ) = G.det ((1,r') : G E ζ')) :
    jointCharacter ε η ζ a b p q r *
      (chiAdelic (Unitary.toUnits (frameWeight ε η ζ p q r / frameWeight ε' η' ζ' p' q' r')))⁻¹ =
      jointCharacter ε' η' ζ' a b p' q' r' := by
  rw [joint_factor,joint_factor,hp,hq,hr,chiAdelic_toUnits]
  simp [div_eq_mul_inv,mul_assoc]
  left
  rw [mul_left_comm,mul_inv_cancel₀ (Circle.coe_ne_zero _),mul_one]

end Colmez.Seesaw
