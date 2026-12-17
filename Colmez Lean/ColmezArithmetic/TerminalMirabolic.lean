import ColmezArithmetic.TerminalCharacter

/-!
# The mirabolic criterion in the shifted basis

The component calculation adapts Axiom Math,
New/UpperBound/Divisibility/SetupAtLevel.lean, lines 221–233,
242–295 and 330–348, revision c578e9b1 (Apache 2.0).
Here the two split halves and the initial row set are arbitrary.
-/
noncomputable section
open Matrix Finset Valued WithZero New New.IsSplitLevel New.Gf
namespace Colmez.Terminal

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {P S : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime] [hP : IsSplitLevel P N]

lemma directDatum_ne_zero_iff (M : Matrix (n ⊕ Unit) (n ⊕ Unit) (LocProd P)) :
    directDatum M ≠ 0 ↔ ∀ w : P,
      (∀ b c : (n ⊕ Unit), v (M b c w) ≤ 1) ∧
      ∀ b : (n ⊕ Unit), v (M b (.inr ()) w - if b.isLeft then 0 else 1) ≤ exp (-1) := by
  -- non-vanishing means integral entries and last column `lastBasisVector` after reduction
  have h_lift : directDatum M ≠ 0 ↔ ∃ h : ∀ b c : (n ⊕ Unit), M b c ∈ SemilocalField.O,
      ∀ b : (n ⊕ Unit), hP.reduction ⟨M b (.inr ()), h b (.inr ())⟩ =
        lastBasisVector b := by
    simp [directDatum, lastColDatum, liftFn_apply, funext_iff (α := (n ⊕ Unit)), -Sum.forall]
    exact exists_congr fun _ ↦ by split_ifs <;> simp [*]
  simp [h_lift, mem_O_locProd, reduction_eq_iff, hP.v_natCast,
    div_le_one₀, ZMod.val_one, ← forall_and, forall_comm (β := P),
    -Subtype.forall, -ZMod.natCast_val]

variable [hS : IsSplitLevel S N]

abbrev shift (n : Type) [Fintype n] [DecidableEq n] (S : Finset (FinPlace E)) :
    Gf E (n ⊕ Unit) := hP.terminalEmbed (hP.diagN n S)

include hS in
set_option maxHeartbeats 850000 in
lemma directDatum_conj_ne_zero_iff (k : Gf E (n ⊕ Unit)) :
    directDatum (atPlaces P ((shift (P := P) n S)⁻¹ * k * shift (P := P) n S)).val ≠ 0 ↔
      ∀ w ∈ P,
        (∀ b c : (n ⊕ Unit), v (k.atPlace w b c) ≤ 1) ∧
        (star w ∈ S → ∀ b : (n ⊕ Unit),
          v (((k⁻¹.atPlace (star w)).val - 1) (.inr ()) b) ≤ exp (-1)) ∧
        (w ∈ S → ∀ b : (n ⊕ Unit), v (((k.atPlace w).val - 1) (.inr ()) b) ≤ exp (-1)) := by
  classical
  rw [directDatum_ne_zero_iff, Subtype.forall']
  refine forall_congr' fun w ↦ ?_
  -- Conjugation multiplies the last column by `t` and divides the last row by `t`, where `t = N`
  -- at `w ∣ π` and `t = 1` otherwise.
  let t (i : (n ⊕ Unit)) : LocField w.val :=
    if i.isLeft then 1 else if w.val ∈ S then N else 1
  have h_conj (b c : (n ⊕ Unit)) :
      (atPlaces P ((shift (P := P) n S)⁻¹ * k * shift (P := P) n S)).val b c w =
        (t b)⁻¹ * k.atPlace w b c * t c := by
    have h_entry : atPlaces P k b c w = k.atPlace w b c := rfl
    cases b <;> cases c <;> simp [shift,t, ← map_inv, diagN, h_entry, apply_ite Units.val]
  -- The last row of `k⁻¹` at `w̄` is the conjugate of the last column of `k` at `w`.
  have h_star (b : (n ⊕ Unit)) : v (((k⁻¹.atPlace (star w.val)).val - 1) (.inr ()) b) =
      v (k.atPlace w b (.inr ()) - if b.isLeft then 0 else 1) := by
    rw [← v_conjLoc rfl (k.atPlace w b (.inr ()) - _)]
    cases b <;> simp [k⁻¹.atPlace_star rfl, ← map_inv]
  simp only [h_conj, h_star]
  by_cases hw : w.val ∈ S
  · -- Integrality of the conjugate is the congruence on the last row off the corner entry; the
    -- congruence on its last column covers the corner entry and otherwise says that the last
    -- column of `k` is integral.
    have hN : v (N : LocField w.val) = exp (-1) :=
      hP.v_natCast w w.prop
    have h_exp : exp (-1 : ℤ) ≤ 1 := exp_le_exp.2 (by norm_num : (-1 : ℤ) ≤ 0)
    let M : Matrix (n ⊕ Unit) (n ⊕ Unit) (LocField w.val) := k.atPlace w
    -- Both sides entry by entry: upper block, last row, last column, corner, then the congruences.
    suffices h_entries : (∀ a a', v (M (.inl a) (.inl a')) ≤ 1) ∧
          (∀ a, v (M (.inr ()) (.inl a)) ≤ exp (-1)) ∧
          (∀ a, exp (-1) * v (M (.inl a) (.inr ())) ≤ 1) ∧ v (M (.inr ()) (.inr ())) ≤ 1 ∧
          (∀ a, v (M (.inl a) (.inr ())) ≤ 1) ∧ v (M (.inr ()) (.inr ()) - 1) ≤ exp (-1) ↔
        (∀ a a', v (M (.inl a) (.inl a')) ≤ 1) ∧ (∀ a, v (M (.inr ()) (.inl a)) ≤ 1) ∧
          (∀ a, v (M (.inl a) (.inr ())) ≤ 1) ∧ v (M (.inr ()) (.inr ())) ≤ 1 ∧
          (∀ a, v (M (.inr ()) (.inl a)) ≤ exp (-1)) ∧ v (M (.inr ()) (.inr ()) - 1) ≤ exp (-1) by
      simpa [M, t, hw, hN, hS.star_notMem _ hw, inv_mul_le_one₀,
        mul_right_comm, Unique.forall_iff, inv_mul_cancel_of_invertible, forall_and, and_assoc,
        -WithZero.inv_exp] using h_entries
    constructor
    · rintro ⟨h_block, h_row, -, h_corner, h_col, h_cong⟩
      exact ⟨h_block, fun a ↦ (h_row a).trans h_exp, h_col, h_corner, h_row, h_cong⟩
    · rintro ⟨h_block, -, h_col, h_corner, h_row, h_cong⟩
      exact ⟨h_block, h_row, fun a ↦ mul_le_one' h_exp (h_col a), h_corner, h_col, h_cong⟩
  · -- Both sides ask for integrality and the congruence on the last column.
    have h_star_mem : star w.val ∈ S :=
      ((hS.natCast_mem_iff _).1 ((hP.natCast_mem_iff _).2 (.inl w.prop))).resolve_left hw
    simp [t, hw, h_star_mem]


include hS in
theorem standard_and_row_of_mirabolic {g : Gf E (n ⊕ Unit)}
    (h_supp : g ∈ supportedOn (n ⊕ Unit) P)
    (h_mir : atPlaces P ((shift (P := P) n S)⁻¹ * g * shift (P := P) n S) ∈ mirabolic) :
    g ∈ stdLevel E (n ⊕ Unit) ∧ ∀ w ∈ S, ∀ b : n ⊕ Unit,
      v (((g.atPlace w).val - 1) (.inr ()) b) ≤ exp (-1) := by
  choose h_int _ h_row using (directDatum_conj_ne_zero_iff (P := P) (S := S) g).1
    (directDatum_ne_zero_of_mem_mirabolic h_mir)
  choose h_int_inv h_row_inv _ using (directDatum_conj_ne_zero_iff (P := P) (S := S) g⁻¹).1
    (directDatum_ne_zero_of_mem_mirabolic (by simpa [mul_assoc] using inv_mem h_mir))
  have h_std : g ∈ stdLevel E (n ⊕ Unit) :=
    (mem_stdLevel_iff_of_supportedOn h_supp).2 fun w hw ↦ mem_intGL.2 ⟨h_int w hw, h_int_inv w hw⟩

  refine ⟨h_std, fun w hw => ?_⟩
  obtain hw_mem | hw_star : w ∈ P ∨ star w ∈ P :=
    (hP.natCast_mem_iff w).1 ((hS.natCast_mem_iff w).2 (.inl hw))
  · exact h_row w hw_mem hw
  · -- If `w̄ ∈ Σ_N`, use the condition on `g⁻¹` at `w̄`.
    specialize h_row_inv (star w) hw_star
    rw [star_star, inv_inv] at h_row_inv
    exact h_row_inv hw

end Colmez.Terminal
