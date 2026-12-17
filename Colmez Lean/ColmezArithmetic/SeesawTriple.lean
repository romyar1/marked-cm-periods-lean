import Lib.Weil.DualPair.TwoEdges

/-!
# Splitting a finite equivariant map into a pair evaluation

On finite parts the arrow tensor is an isomorphism onto its image.
This transfers an identity for the triple Weil operators on joined
data to the tensor identity for the two separate edges.
-/

noncomputable section
open New New.Space New.Seesaw NumberField
open scoped Classical TensorProduct
namespace Colmez.Seesaw

variable {E ι κ μ I J K : Type} [Field E] [CMType E] [WeilData E]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    {ε : ι → ℤˣ} {η : κ → ℤˣ} {ζ : μ → ℤˣ}
    {ε' : I → ℤˣ} {η' : J → ℤˣ} {ζ' : K → ℤˣ}
    {V : Space E ι ε} {W : Space E κ η} {X : Space E μ ζ}
    {V' : Space E I ε'} {W' : Space E J η'} {X' : Space E K ζ'}
    (F : 𝒮 (W.hom (flipSum V X)) →ₗ[ℂ] 𝒮 (W'.hom (flipSum V' X')))

def splitMap : 𝒮 (W.hom (flipSum V X)) →ₗ[ℂ]
    (V'.hom W').finitePart ⊗[ℂ] (W'.hom X').finitePart :=
  arrowTensor.leftInverse ∘ₗ F

theorem joined_mem (t : (V.hom W).finitePart ⊗[ℂ] (W.hom X).finitePart) :
    arrowTensor t ∈ (W.hom (flipSum V X)).finitePart :=
  range_arrowTensor.le (LinearMap.mem_range_self _ _)

theorem splitMap_joined (hF : ∀ f ∈ (W.hom (flipSum V X)).finitePart,
    F f ∈ (W'.hom (flipSum V' X')).finitePart)
    (t : (V.hom W).finitePart ⊗[ℂ] (W.hom X).finitePart) :
    arrowTensor (splitMap F (arrowTensor t)) = F (arrowTensor t) :=
  Function.LeftInverse.rightInvOn_range leftInverse_arrowTensor
    (range_arrowTensor.ge (hF _ (joined_mem t)))

variable (a b : AutChar E) (p : Gf E ι) (q : Gf E κ) (r : Gf E μ)
    (p' : Gf E I) (q' : Gf E J) (r' : Gf E K)

def TripleIntertwines : Prop :=
  ∀ f ∈ (W.hom (flipSum V X)).finitePart,
    F (tripleWeil a b ((1,p),(1,q),1,r) f) = tripleWeil a b ((1,p'),(1,q'),1,r') (F f)

theorem splitMap_equivariant (hF : ∀ f ∈ (W.hom (flipSum V X)).finitePart,
    F f ∈ (W'.hom (flipSum V' X')).finitePart)
    (h : TripleIntertwines F a b p q r p' q' r')
    (Φ : (V.hom W).finitePart) (Ψ : (W.hom X).finitePart) :
    splitMap F (arrowProduct (liftWeilFin a (p,q) Φ).val (liftWeilFin b (q,r) Ψ).val) =
      TensorProduct.map (liftWeilFin a (p',q')) (liftWeilFin b (q',r'))
        (splitMap F (arrowProduct Φ.val Ψ.val)) := by
  let t := Φ ⊗ₜ[ℂ] Ψ
  change splitMap F (arrowTensor (TensorProduct.map (liftWeilFin a (p,q))
    (liftWeilFin b (q,r)) t)) = TensorProduct.map _ _ (splitMap F (arrowTensor t))
  apply injective_arrowTensor
  rw [splitMap_joined F hF, arrowTensor_map_liftWeilFin, h _ (joined_mem t),
    arrowTensor_map_liftWeilFin,splitMap_joined F hF]

end Colmez.Seesaw
