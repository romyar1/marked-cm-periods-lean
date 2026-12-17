import SharedLean.CM.BettiLattice
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# The lattice of diagonal maps between CM tori

Evaluation on any nonzero period embeds this lattice in the target
period lattice. A finite index orbit in the source gives the reverse
rank inequality. In particular a basis consists entirely of isogenies
on the complex tori.
-/
noncomputable section
open NumberField Module
open scoped Classical
namespace SharedLean.CM
variable {E ι : Type*} [Field E] [NumberField E] [Fintype ι]

def diagonalMaps (Λ Λ' : Submodule ℤ (ι → ℂ)) : Submodule ℤ (ι → ℂ) where
  carrier := {d | ∀ z ∈ Λ, d * z ∈ Λ'}
  zero_mem' z _ := by rw [zero_mul]; exact Λ'.zero_mem
  add_mem' {x y} hx hy z hz := by rw [add_mul]; exact Λ'.add_mem (hx z hz) (hy z hz)
  smul_mem' a x hx z hz := by rw [smul_mul_assoc]; exact Λ'.smul_mem _ (hx z hz)

variable {τ : ι → E →ₐ[ℚ] ℂ} {Λ Λ' : Submodule ℤ (ι → ℂ)}
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] [DiscreteTopology Λ'] [IsZLattice ℝ Λ']

theorem StablePeriods.vector (h : StablePeriods τ Λ) (hd : 2 * Fintype.card ι = finrank ℚ E) :
    ∃ v ∈ Λ, v ≠ 0 ∧ ∀ i, v i ≠ 0 := by
  have hp := Module.finrank_pos (R := ℚ) (M := E)
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
  obtain ⟨v,hv,hi⟩ := period_coordinate Λ i
  have hn : v ≠ 0 := fun he => hi (congrFun he i)
  exact ⟨v,hv,hn,h.all_nonzero hd hv hn⟩

theorem StablePeriods.injective_diagonal (h : StablePeriods τ Λ) (h' : StablePeriods τ Λ')
    (hd : 2 * Fintype.card ι = finrank ℚ E) (d : diagonalMaps Λ Λ') (hn : d ≠ 0) :
    ∀ i, d.val i ≠ 0 := by
  obtain ⟨v,hv,_,hnv⟩ := h.vector hd
  have hn' : d.val * v ≠ 0 := by
    intro he
    apply hn
    apply Subtype.ext
    funext i
    exact (mul_eq_zero.mp (congrFun he i)).resolve_right (hnv i)
  exact fun i => left_ne_zero_of_mul (h'.all_nonzero hd (d.prop v hv) hn' i)

theorem StablePeriods.diagonal_rank (h : StablePeriods τ Λ) (h' : StablePeriods τ Λ')
    (hd : 2 * Fintype.card ι = finrank ℚ E) :
    Module.Finite ℤ (diagonalMaps Λ Λ') ∧ finrank ℤ (diagonalMaps Λ Λ') = finrank ℚ E := by
  obtain ⟨v,hv,hn,hnv⟩ := h.vector hd
  let ev : diagonalMaps Λ Λ' →ₗ[ℤ] Λ' :=
    { toFun d := ⟨d.val * v,d.prop _ hv⟩
      map_add' a b := Subtype.ext (add_mul a.val b.val v)
      map_smul' a b := Subtype.ext (smul_mul_assoc a b.val v) }
  have hev : Function.Injective ev := by
    intro a b he
    exact Subtype.ext (funext fun i => mul_right_cancel₀ (hnv i)
      (congrFun (congrArg Subtype.val he) i))
  have hf := Module.Finite.of_injective ev hev
  refine ⟨hf,le_antisymm ?_ ?_⟩
  · have hu := LinearMap.finrank_le_finrank_of_injective hev
    rw [ZLattice.rank ℝ Λ',finrank_pi_fintype] at hu
    simpa [Complex.finrank_real_complex,mul_comm,← hd] using hu
  obtain ⟨N,hN,ho⟩ := h.orbit hd hv hn
  let t := fun (w : Λ') (i : ι) => (N : ℂ) * w.val i / v i
  have ht (w) : t w ∈ diagonalMaps Λ Λ' := by
    intro z hz
    obtain ⟨a,ha⟩ := ho z hz
    have he : t w * z = fun i => τ i (a : E) * w.val i := by
      ext i
      have hi := congrFun ha i
      change τ i a * v i = N • z i at hi
      rw [nsmul_eq_mul] at hi
      change (N : ℂ) * w.val i / v i * z i = _
      rw [div_mul_eq_mul_div,div_eq_iff (hnv i),mul_right_comm,← hi,mul_right_comm]
    rw [he]
    exact h' a _ w.prop
  let r : Λ' →ₗ[ℤ] diagonalMaps Λ Λ' := AddMonoidHom.toIntLinearMap <|
    AddMonoidHom.mk' (fun w => (⟨t w,ht w⟩ : diagonalMaps Λ Λ')) (fun w u => by
      apply Subtype.ext
      funext i
      change (N : ℂ) * (w.val i + u.val i) / v i = t w i + t u i
      rw [mul_add,add_div])
  have hr : Function.Injective r := by
    intro a b he
    apply Subtype.ext
    funext i
    have hi : (N : ℂ) * a.val i / v i = N * b.val i / v i := congrFun (congrArg Subtype.val he) i
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')
      (mul_right_cancel₀ (inv_ne_zero (hnv i)) (by simpa only [div_eq_mul_inv] using hi))
  have hl := LinearMap.finrank_le_finrank_of_injective hr
  rw [ZLattice.rank ℝ Λ',finrank_pi_fintype] at hl
  simpa [Complex.finrank_real_complex,mul_comm,← hd] using hl

end SharedLean.CM
