import ColmezArithmetic.SeesawJoinedShift

/-!
# Joining the two auxiliary and terminal vacuum shifts

The marked column lives on one terminal half. Taking its adjoint
switches to the conjugate half, where the marked row already lives.
Both phases are one. The only remaining scalar is the product of the
two vacuum normalizations.
-/
noncomputable section
open New New.Space New.Seesaw New.Weil New.stdLattice NumberField Matrix
open scoped Classical TensorProduct
namespace Colmez.Seesaw

variable {E I J K : Type} [Field E] [CMType E] [WeilData E] [Fintype I] [DecidableEq I]
    {ε : I → ℤˣ} (V : Space E I ε) (𝔪 : Modulus E) {S : Finset (FinPlace E)}
    (hoff : ∀ w ∈ S, w ∉ 𝔪.places ∧ star w ∉ 𝔪.places)

include hoff in
theorem shift_auxiliary (u : I → 𝔸f E) (hu : ∀ i, terminalIdem S * u i = u i)
    (z : I → Ô E) (c : ℂ) :
    V.finHeisenbergOp (u + residueDisplacement 𝔪 z) (c • V.vacElem) =
      V.finHeisenbergOp u (V.finHeisenbergOp (residueDisplacement 𝔪 z) (c • V.vacElem)) := by
  have hz := zero_auxiliary 𝔪 hoff z
  have hi : residueDisplacement 𝔪 z ∈ integralBox I (S : Set (FinPlace E)).conjClosure :=
    mem_integralBox.mpr fun i ↦ (hz i).symm ▸ zero_mem _
  rw [← terminal_shift V u (residueDisplacement 𝔪 z) hu hz c]
  simp only [map_smul,projOn_finHeisenbergOp_vacElem,ite_eq_left hi]

variable [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    {η : J → ℤˣ} {ζ : K → ℤˣ} (W : Space E J η) (X : Space E K ζ)

include hoff in
theorem joined_vacua (hS : (S : Set (FinPlace E)).IsConjDisjoint)
    (u : J × I → 𝔸f E) (v : K × J → 𝔸f E) (hs : idem (S : Set (FinPlace E)) • u = u)
    (hu : ∀ i, terminalIdem S * u i = u i) (hv : ∀ i, terminalIdem S * v i = v i)
    (z : J × I → Ô E) (w : K × J → Ô E) (c d : ℂ) :
    arrowProduct ((V.hom W).finHeisenbergOp (u + residueDisplacement 𝔪 z) (c • (V.hom W).vacElem))
      ((W.hom X).finHeisenbergOp (v + residueDisplacement 𝔪 w) (d • (W.hom X).vacElem)) =
      (c*d) • (W.hom (flipSum V X)).finHeisenbergOp (joinedShift u v)
        ((W.hom (flipSum V X)).finHeisenbergOp
          (joinedShift (residueDisplacement 𝔪 z) (residueDisplacement 𝔪 w))
            (W.hom (flipSum V X)).vacElem) := by
  have hd : (star ⁻¹' (S : Set (FinPlace E))).IsConjDisjoint := by
    apply Set.disjoint_left.mpr
    intro w hw hw'
    exact Set.disjoint_left.mp hS (show star w ∈ (S : Set (FinPlace E)) from hw) hw'
  have hsu : star (idem (star ⁻¹' (S : Set (FinPlace E)))) • u = u := by
    rw [← star_idem,star_star,hs]
  rw [shift_auxiliary _ 𝔪 hoff u hu,shift_auxiliary _ 𝔪 hoff v hv,
    arrowProduct_joined V W X hd _ _ hsu]
  simp only [map_smul,_root_.smul_apply,arrowProduct_auxiliary,smul_smul,mul_comm d c]

end Colmez.Seesaw
