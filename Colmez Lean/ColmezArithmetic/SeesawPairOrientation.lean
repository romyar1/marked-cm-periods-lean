import ColmezArithmetic.SeesawOriented
import ColmezArithmetic.SeesawJoinedShift

/-!
# The mixed denominator and the two original arrow coordinates

The inverse change of coordinates uses minus the distinguished
norm-minus-one unit on the first block. It converts the single
family of residue lifts into precisely the two shifts of the pair.
-/
noncomputable section
open New New.Weil New.Space New.stdLattice NumberField Matrix
open scoped Classical
namespace Colmez.Seesaw

variable {E I J K : Type} [Field E] [CMType E] (𝔪 : Modulus E)

abbrev PairCells (I J K : Type) := (I ⊕ K) × J

def sideWeight (i : PairCells I J K) : 𝔸f E :=
  Sum.elim (fun _ ↦ 𝔪.generator.val) (fun _ ↦ star 𝔪.generator.val) i.1

def twistLeft (a : 𝔸f E) (x : PairCells I J K → 𝔸f E) : PairCells I J K → 𝔸f E :=
  fun q ↦ Sum.elim (fun _ ↦ a * star (x q)) (fun _ ↦ x q) q.1

theorem twistLeft_integral {a : 𝔸f E} (ha : a ∈ Ô E) {x : PairCells I J K → 𝔸f E}
    (hx : x ∈ stdLattice E _) : twistLeft a x ∈ stdLattice E _ := by
  rintro ⟨i|k,j⟩
  · exact mul_mem ha (star_mem_Ô (hx (.inl i,j)))
  · exact hx (.inr k,j)

variable [WeilData E]
local notation "η" => (normNegOne (E := E) : 𝔸f E)

def pairRotation : (PairCells I J K → 𝔸f E) ≃+ (PairCells I J K → 𝔸f E) where
  toFun := twistLeft η
  invFun := twistLeft (-η)
  left_inv x := by
    ext ⟨i|k,j⟩ : 1
    · simp [twistLeft,star_mul',← mul_assoc,mul_comm _ (star _)]
    · rfl
  right_inv x := by
    ext ⟨i|k,j⟩ : 1
    · simp [twistLeft,star_mul',← mul_assoc,mul_comm _ (star _)]
    · rfl
  map_add' x y := by
    ext ⟨i|k,j⟩ : 1
    · simp [twistLeft,mul_add]
    · rfl

def pairOrientation : Orientation 𝔪 (PairCells I J K) where
  weight := sideWeight 𝔪
  coord := pairRotation
  integral x := by
    have hη : η ∈ Ô E := normNegOne.val.prop
    constructor
    · intro h
      have h' : pairRotation.symm (pairRotation x) ∈ stdLattice E _ :=
        twistLeft_integral (neg_mem hη) h
      rwa [AddEquiv.symm_apply_apply] at h'
    · exact twistLeft_integral hη
  clears x hx := by
    rintro ⟨i|k,j⟩
    · have hu := star_mem_Ô (hx (.inl i,j))
      change star 𝔪.generator.val * (η * star (x (.inl i,j))) ∈ Ô E
      rw [mul_left_comm,← star_mul']
      exact mul_mem normNegOne.val.prop hu
    · exact hx (.inr k,j)

private theorem twistLeft_joined (v : PairCells I J K → 𝔸f E) :
    twistLeft (-η) v = joinedShift (fun q : J × I ↦ v (.inl q.2,q.1))
      (fun q : K × J ↦ v (.inr q.1,q.2)) := by
  ext ⟨i|k,j⟩ : 1 <;> rfl

omit [WeilData E] in
private theorem residue_pullback {A B : Type} (v : A → Ô E) (f : B → A) :
    (fun q ↦ residueDisplacement 𝔪 v (f q)) =
      residueDisplacement 𝔪 (fun q ↦ v (f q)) := by
  funext q
  simp only [residueDisplacement,Pi.star_apply,Pi.smul_apply,Function.comp_apply]

theorem pairOrientation_shift
    (z : (PairCells I J K → 𝔪.ResidueRing) → PairCells I J K → Ô E)
    (d : PairCells I J K → 𝔪.ResidueRing) :
    (pairOrientation 𝔪).shift z d =
      joinedShift (residueDisplacement 𝔪 (fun q : J × I ↦ z d (.inl q.2,q.1)))
        (residueDisplacement 𝔪 (fun q : K × J ↦ z d (.inr q.1,q.2))) := by
  change twistLeft (-η) (residueDisplacement 𝔪 (z d)) = _
  rw [twistLeft_joined]
  exact congrArg₂ joinedShift (residue_pullback 𝔪 (z d) (fun q : J × I ↦ (.inl q.2,q.1)))
    (residue_pullback 𝔪 (z d) (fun q : K × J ↦ (.inr q.1,q.2)))

theorem joined_denominator (z : J × I → Ô E) (w : K × J → Ô E) (q : PairCells I J K) :
    sideWeight 𝔪 q * joinedShift (residueDisplacement 𝔪 z) (residueDisplacement 𝔪 w) q ∈ Ô E := by
  obtain ⟨i|k,j⟩ := q
  · have h := star_mem_Ô (displacement_integral 𝔪 z (j,i))
    change 𝔪.generator.val * (-η * star (residueDisplacement 𝔪 z (j,i))) ∈ Ô E
    rw [mul_left_comm]
    exact mul_mem (neg_mem normNegOne.val.prop) (by simpa only [Pi.smul_apply,smul_eq_mul,
      star_mul',star_star] using h)
  · exact displacement_integral 𝔪 w (k,j)

end Colmez.Seesaw
