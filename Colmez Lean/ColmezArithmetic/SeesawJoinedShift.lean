import ColmezArithmetic.SeesawTriple
import ColmezArithmetic.RankDisjointVacua

/-!
# The displacement on the joined pair of edges

The adjoint changes the auxiliary side on the first block. Its
semicharacter is one, since the modulus is disjoint from its
conjugate. These identities keep track of the original coordinates.
-/
noncomputable section
open New New.Space New.Seesaw New.Weil New.stdLattice NumberField Matrix
open scoped Classical TensorProduct
namespace Colmez.Seesaw

variable {E I J K : Type} [Field E] [CMType E] [WeilData E]

def joinedShift (u : J × I → 𝔸f E) (v : K × J → 𝔸f E) : (I ⊕ K) × J → 𝔸f E :=
  fun q ↦ Sum.elim (fun i ↦ -(normNegOne (E := E) : 𝔸f E) * star (u (q.2,i)))
    (fun k ↦ v (k,q.2)) q.1

theorem joined_left (u : J × I → 𝔸f E) (v : K × J → 𝔸f E) :
    (fun q : J × I ↦ (normNegOne (E := E) : 𝔸f E) *
      star (joinedShift u v (.inl q.2,q.1))) = u := by
  funext q
  simp only [joinedShift,Sum.elim_inl,star_mul',star_neg,star_star,mul_neg,← mul_assoc]
  rw [mul_comm _ (star _),star_normNegOne_mul_self]
  simp

theorem joined_support {S : Set (FinPlace E)} (u : J × I → 𝔸f E) (v : K × J → 𝔸f E)
    (hu : star (idem S) • u = u) :
    idem S • (fun q : J × I ↦ joinedShift u v (.inl q.2,q.1)) =
      (fun q : J × I ↦ joinedShift u v (.inl q.2,q.1)) := by
  have he : idem S • star u = star u := by simpa [star_smul] using congrArg star hu
  change idem S • (-(normNegOne (E := E) : 𝔸f E) • star u) = _
  rw [smul_comm,he]
  rfl

omit [WeilData E] in
theorem displacement_support (𝔪 : Modulus E) (z : I → Ô E) :
    star (idem 𝔪.places) • residueDisplacement 𝔪 z = residueDisplacement 𝔪 z := by
  unfold residueDisplacement
  rw [← star_smul,smul_smul,idem_mul_self]

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    {ε : I → ℤˣ} {η : J → ℤˣ} {ζ : K → ℤˣ}
    (V : Space E I ε) (W : Space E J η) (X : Space E K ζ)

theorem arrowProduct_joined {S : Set (FinPlace E)} (hS : S.IsConjDisjoint)
    (u : J × I → 𝔸f E) (v : K × J → 𝔸f E) (hu : star (idem S) • u = u)
    (f : 𝒮 (V.hom W)) (g : 𝒮 (W.hom X)) :
    arrowProduct ((V.hom W).finHeisenbergOp u f) ((W.hom X).finHeisenbergOp v g) =
      (W.hom (flipSum V X)).finHeisenbergOp (joinedShift u v) (arrowProduct f g) := by
  let y := fun q : J × I ↦ joinedShift u v (.inl q.2,q.1)
  have hy : idem S • y = y := joined_support u v hu
  have hs : semichar y = 1 := by
    apply semichar_eq_one_of_dotProduct_self_eq_zero
    rw [← hy,star_smul,smul_dotProduct,dotProduct_smul,smul_smul,
      mul_comm,idem_mul_star hS,zero_smul]
  rw [finHeisenbergOp_arrowProduct, joined_left, hs,one_pow,one_smul]
  rfl

theorem arrowProduct_auxiliary (𝔪 : Modulus E) (z : J × I → Ô E) (w : K × J → Ô E) :
    arrowProduct ((V.hom W).finHeisenbergOp (residueDisplacement 𝔪 z) (V.hom W).vacElem)
      ((W.hom X).finHeisenbergOp (residueDisplacement 𝔪 w) (W.hom X).vacElem) =
      (W.hom (flipSum V X)).finHeisenbergOp
        (joinedShift (residueDisplacement 𝔪 z) (residueDisplacement 𝔪 w))
        (W.hom (flipSum V X)).vacElem := by
  rw [arrowProduct_joined V W X 𝔪.isConjDisjoint_places _ _ (displacement_support 𝔪 z),
    arrowProduct_vacElem]

end Colmez.Seesaw
