import New.UpperBound.Seesaw.AdmissibleCombinations
import Lib.Adelic.AutomorphicForms.PAdicGauge
import Lib.Weil.DualPair.FiniteAction

/-!
# Local periods of a translated vacuum

A clearing multiplier can be any integral finite adele. The verification
of stability under an integral change of lattice follows Axiom Math,
New/Derivatives/Vacuum/JetIntegrality.lean, lines 228–320 (c578e9b1,
Apache 2.0). Here the CM field and the scalar are arbitrary.
-/
noncomputable section
open New New.Space New.WeilData Matrix NumberField Submodule
open scoped Classical ComplexConjugate
namespace Colmez.Terminal
variable {E n : Type} [Field E] [CMType E] {p : ℕ} {d : 𝔸f E}

def localPeriods (n : Type) (p : ℕ) (d : 𝔸f E) : AddSubgroup (n → 𝔸f E) where
  carrier := {x | ∀ i, ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal →
    Valued.v (evalAt w (d * x i)) ≤ 1}
  zero_mem' := by simp
  add_mem' hx hy i w hw := by simpa [mul_add] using Valued.v.map_add_le (hx i w hw) (hy i w hw)
  neg_mem' hx i w hw := by simpa using hx i w hw

theorem lattice_le_local (hd : d ∈ Ô E) : stdLattice E n ≤ localPeriods n p d :=
  fun _ hx i w _ => mem_Ô.mp (mul_mem hd (hx i)) w

variable [Fintype n] [DecidableEq n]

theorem local_move {g : Gf E n} (hg : g ∈ integralAbove n p)
    {x : n → 𝔸f E} (hx : x ∈ localPeriods n p d) :
    (g : Matrix n n (𝔸f E)) *ᵥ x ∈ localPeriods n p d := by
  intro i w hw
  have he : evalAt w (d * ((g : Matrix n n (𝔸f E)) *ᵥ x) i) =
      ((Gf.atPlace w g).val *ᵥ fun j : n => evalAt w (d * x j)) i := by
    have h (j : n) :
        (Gf.atPlace w g).val i j = evalAt w ((g : Matrix n n (𝔸f E)) i j) := rfl
    simp [mulVec,dotProduct,Finset.mul_sum,mul_left_comm d,h]
  rw [he]
  exact (mulVec_mem_intVectors_iff (hg w hw)).2 (fun j => hx j w hw) i

variable [WeilData E] [Fact p.Prime] [PadicPlace p]
    {ε : n → ℤˣ} (V : Space E n ε) (c : ℂ)

def shifts (d : 𝔸f E) : Submodule (embValRing (p := p)) (𝒮 V) :=
  span embValRing {V.finHeisenbergOp x (c • V.vacElem) | x ∈ localPeriods n p d}

theorem shift_mem {x : n → 𝔸f E} (hx : x ∈ localPeriods n p d) :
    V.finHeisenbergOp x (c • V.vacElem) ∈ shifts (p := p) V c d :=
  subset_span ⟨x,hx,rfl⟩

theorem shift_smul {z : ℂ} {f : 𝒮 V} (hz : ‖ιₚ z‖ ≤ 1)
    (hf : f ∈ shifts (p := p) V c d) : z • f ∈ shifts (p := p) V c d :=
  smul_mem _ (⟨z,hz⟩ : embValRing) hf

theorem shift_add {x : n → 𝔸f E} {f : 𝒮 V} (hx : x ∈ localPeriods n p d)
    (hf : f ∈ shifts (p := p) V c d) :
    V.finHeisenbergOp x f ∈ shifts (p := p) V c d := by
  induction hf using span_induction with
  | mem _ h =>
    obtain ⟨y,hy,rfl⟩ := h
    rw [finHeisenbergOp_finHeisenbergOp]
    exact shift_smul V c (ιₚ.toMonoidHom.isOfFinOrder (isOfFinOrder_ψf _)).norm_eq_one.le
      (shift_mem V c (add_mem hx hy))
  | zero => simp
  | add f f' _ _ hf hf' => simpa using add_mem hf hf'
  | smul a f _ hf => simpa using smul_mem _ a hf

end Colmez.Terminal
