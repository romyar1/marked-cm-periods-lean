import ColmezArithmetic.SeesawPolePair

/-!
# Reading terminal lattice representatives directly from a matrix

A column condition controls the image of every integral vector.
The adjoint formula turns divisibility on the two marked entries
into integral preimages for every residue translation.
-/
noncomputable section
open New New.Space New.Weil New.stdLattice New.IsSplitLevel NumberField Matrix
open scoped Classical
namespace Colmez.Seesaw

variable {E I J K : Type} [Field E] [CMType E] [WeilData E]
    [Fintype I] [Fintype K] [Fintype J] [DecidableEq I] [DecidableEq K] [DecidableEq J]
    (a : I) (b : K) (S : Finset (FinPlace E)) (N : ℕ)
    (g : Gf E (PairCells I J K))

local notation "η" => (normNegOne (E := E) : 𝔸f E)
local notation "e" => idem (S : Set (FinPlace E))

structure PoleMatrix : Prop where
  bounds : ∀ q, PoleBounds a b S N (fun r ↦ terminalIdem S * g.val.val r q)
  divisible : ∀ j q, ∃ d ∈ Ô E, e * (g.val.val (.inl a,j) q + η * g.val.val (.inr b,j) q) = N * d

omit [DecidableEq I] [DecidableEq K] [DecidableEq J] [Fintype I] [Fintype J] [Fintype K] in
theorem PoleBounds.sum {A : Type} [Fintype A] (v : A → PairCells I J K → 𝔸f E)
    (h : ∀ q, PoleBounds a b S N (v q)) (w : A → 𝔸f E) (hw : w ∈ stdLattice E A) :
    PoleBounds a b S N (fun r ↦ ∑ q, v q r * w q) := by
  constructor
  · exact fun i hi j ↦ (Ô E).sum_mem fun q _ ↦ mul_mem ((h q).left i hi j) (hw q)
  · exact fun k hk j ↦ (Ô E).sum_mem fun q _ ↦ mul_mem ((h q).right k hk j) (hw q)
  · intro j
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply (Ô E).sum_mem
    intro q _
    rw [← mul_assoc, ← add_mul]
    exact mul_mem ((h q).link j) (hw q)
  · intro j
    rw [Finset.mul_sum]
    exact (Ô E).sum_mem fun q _ ↦ by rw [← mul_assoc]; exact mul_mem ((h q).off j) (hw q)
  · intro j
    rw [star_sum,Finset.mul_sum,Finset.mul_sum]
    apply (Ô E).sum_mem
    intro q _
    rw [star_mul', ← mul_assoc (N : 𝔸f E), ← mul_assoc e]
    exact mul_mem ((h q).pole j) (star_mem_Ô (hw q))

variable [Fact N.Prime] [hS : IsSplitLevel S N]

theorem PoleMatrix.classes (h : PoleMatrix a b S N g) (w : PairCells I J K → 𝔸f E)
    (hw : w ∈ stdLattice E _) :
    ∃! y : J → S → ZMod N, terminalIdem S • (g.val.val *ᵥ w) - polePair a b y ∈ stdLattice E _ := by
  apply polePair_unique
  have he := PoleBounds.sum a b S N _ h.bounds w hw
  simpa only [mulVec,dotProduct,Pi.smul_def,smul_eq_mul,Finset.mul_sum,mul_assoc] using he

theorem PoleMatrix.preimage (h : PoleMatrix a b S N g) (y : J → S → ZMod N) :
    g⁻¹.val.val *ᵥ polePair a b y ∈ stdLattice E _ := by
  rw [U.inv_val_eq_conjTranspose]
  intro q
  change (∑ r, star (g.val.val r q) * polePair a b y r) ∈ Ô E
  rw [Fintype.sum_prod_type_right]
  apply (Ô E).sum_mem
  intro j _
  obtain ⟨d,hd,he⟩ := h.divisible j q
  let l := g.val.val (.inl a,j) q
  let r := g.val.val (.inr b,j) q
  let t := residueOverN (y j)
  have hz : (l + η * r) * t ∈ Ô E := by
    have ht : e * t = t := idem_mul_residueOverN _
    rw [← ht,← mul_assoc,mul_comm _ e,show e * (l + η * r) = N * d from he,
      mul_comm (N : 𝔸f E),mul_assoc]
    exact mul_mem hd (pole_cleared (y j))
  have hh : ∑ i : I ⊕ K, star (g.val.val (i,j) q) * polePair a b y (i,j) =
      η * star ((l + η * r) * t) := by
    simp only [Fintype.sum_sum_type,polePair,Sum.elim_inl,Sum.elim_inr,mul_ite,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    change star l * (η * star t) + star r * -star t = _
    rw [star_mul',star_add,star_mul',← mul_assoc η _ (star t),mul_add,← mul_assoc η (star η),
      mul_comm η (star η),star_normNegOne_mul_self]
    ring
  rw [hh]
  exact mul_mem normNegOne.val.prop (star_mem_Ô hz)

end Colmez.Seesaw
