import Lib.Adelic.AutomorphicForms.AutomorphicAsAlgebraic

/-!
# Extracting the compact weight from a regular list

We order the halved entries by repeatedly removing the minimum. At
each step the difference between two successive values, less one,
is the number of columns of the corresponding height. This directly
constructs a weight suitable for `Space.toAlgForm`. The argument is
related to Axiom Math's `New.Determinant.AuxiliaryForms.RegularParameters`.
-/

open New Finset

namespace Colmez.RankChain

/-- Gap multiplicities and the last entry for a finite decreasing list. -/
theorem positions {n : Type} (v : n → ℤ) (hv : Function.Injective v) (S : Finset n) :
    ∃ (f : ℕ → ℕ) (e : ℤ), (S.Nonempty → ∃ a ∈ S, v a = e) ∧
      ∀ i ∈ S, ∃ p < S.card,
        v i + p + 1 = e + S.card + ↑(∑ k ∈ Ioo p S.card, f k) := by
  classical
  induction S using induction_on_min_value v with
  | empty => exact ⟨0, 0, by simp⟩
  | insert a S ha hmin ih =>
    obtain ⟨f, e, he, hp⟩ := ih
    let f' := Function.update f S.card (e - v a - 1).toNat
    refine ⟨f', v a, fun _ ↦ ⟨a, mem_insert_self _ _, rfl⟩, ?_⟩
    rw [card_insert_of_notMem ha, forall_mem_insert]
    constructor
    · refine ⟨S.card, by omega, ?_⟩
      have hi : Ioo S.card (S.card+1) = ∅ := by ext; simp
      simp [hi, add_assoc]
    · intro i hi
      obtain ⟨b, hb, hbe⟩ := he ⟨i, hi⟩
      have hlt : v a < e := hbe ▸ (hmin b hb).lt_of_ne (hv.ne (ne_of_mem_of_not_mem hb ha).symm)
      have hnew : (f' S.card : ℤ) = e - v a - 1 := by
        simp only [f', Function.update_self, Int.toNat_of_nonneg (by omega : 0 ≤ e - v a - 1)]
      obtain ⟨p, hp', hp''⟩ := hp i hi
      refine ⟨p, by omega, ?_⟩
      have hold : ∑ k ∈ Ioo p S.card, f' k = ∑ k ∈ Ioo p S.card, f k :=
        sum_congr rfl fun k hk ↦ Function.update_of_ne (mem_Ioo.mp hk).2.ne _ _
      have hi' : Ioo p (S.card+1) = Ioc p S.card := by ext; simp
      rw [hi', ← sum_Ioo_add_eq_sum_Ioc hp', hold]
      omega

/-- Existence of the compact algebraic weight, with determinant
exponent normalized by the last row. -/
theorem compact_weight {n Φ : Type} [Fintype n] [Fintype Φ] {s : n → ℤˣ}
    {l : Φ → n → ℤ} {g : ℕ} (hl : ∀ w, (toHCParam s (l w)).HasGap g) :
    ∃ (κ : Φ → ℕ → ℕ) (e : Φ → ℤ), IsHCParam κ e l := by
  have parity (w : Φ) (i : n) : (l w i + Fintype.card n - 1) % 2 = 0 :=
    Int.even_iff.mp ((hl w).parity i)
  have hhalf (w : Φ) : Function.Injective (fun i ↦ l w i / 2) := by
    intro i j he
    change l w i / 2 = l w j / 2 at he
    have := parity w i
    have := parity w j
    exact (hl w).injective (show l w i = l w j by omega)
  choose f b _ hp using fun w ↦ positions _ (hhalf w) univ
  refine ⟨f, fun w ↦ b w + ↑(Fintype.card n / 2), fun w ↦ ⟨(hl w).injective, ?_⟩⟩
  intro i
  obtain ⟨p, hp', hrow⟩ := hp w i (mem_univ _)
  rw [card_univ] at hp' hrow
  refine ⟨p, hp', ?_⟩
  rw [hcParameter, diagramWeight_apply]
  change l w i / 2 + p + 1 = b w + Fintype.card n + ↑((Ioo p (Fintype.card n)).sum (f w)) at hrow
  have := parity w i
  omega

end Colmez.RankChain
