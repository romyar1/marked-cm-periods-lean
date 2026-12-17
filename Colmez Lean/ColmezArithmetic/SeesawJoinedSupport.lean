import ColmezArithmetic.SeesawJoinedVacua

/-!
# Support of joined terminal shifts and lifted residue shifts
-/
noncomputable section
open New New.Space New.Seesaw New.Weil New.stdLattice NumberField Matrix
open scoped Classical
namespace Colmez.Seesaw

variable {E I J K : Type} [Field E] [CMType E] [WeilData E]
    {S : Finset (FinPlace E)} (u : J × I → 𝔸f E) (v : K × J → 𝔸f E)

theorem joined_scale {e : 𝔸f E} (he : star e = e) :
    e • joinedShift u v = joinedShift (e • u) (e • v) := by
  ext ⟨i|k,j⟩ : 1
  · simp only [joinedShift,Pi.smul_apply,smul_eq_mul,Sum.elim_inl,star_mul',he]
    rw [mul_left_comm]
  · rfl

theorem joined_supported (hu : ∀ i, terminalIdem S * u i = u i)
    (hv : ∀ i, terminalIdem S * v i = v i) :
    terminalIdem S • joinedShift u v = joinedShift u v := by
  rw [joined_scale u v (by simp [terminalIdem])]
  exact congrArg₂ joinedShift (funext hu) (funext hv)

theorem joined_off (𝔪 : Modulus E)
    (hoff : ∀ w ∈ S, w ∉ 𝔪.places ∧ star w ∉ 𝔪.places)
    (z : J × I → Ô E) (w : K × J → Ô E) :
    terminalIdem S • joinedShift (residueDisplacement 𝔪 z) (residueDisplacement 𝔪 w) = 0 := by
  have hz {R : Type} (a : R → Ô E) : terminalIdem S • residueDisplacement 𝔪 a = 0 :=
    funext (zero_auxiliary 𝔪 hoff a)
  rw [joined_scale _ _ (by simp [terminalIdem]),hz,hz]
  ext ⟨i|k,j⟩ : 1 <;> simp [joinedShift]

end Colmez.Seesaw
