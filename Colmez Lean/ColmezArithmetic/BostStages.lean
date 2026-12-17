import ColmezArithmetic.BostCost
import ColmezArithmetic.BostPull
import ColmezArithmetic.BostPeriods
import ColmezArithmetic.BostTower
import ColmezArithmetic.MarkedStage

/-!
# Bounded vacuum scales uniformly along the marked tower
-/

noncomputable section
namespace Colmez.ChosenBottom.Stage

open New NumberField SharedLean.CM Filter IsCyclotomicExtension
open scoped Classical
open Scales Vacuum
variable {E : Type} [Field E] [NumberField E] {S : EmbeddingType E}
    {η : E →ₐ[ℚ] ℂ} {a : ChosenBottom S η} {y : ℕ}

/-- Only one host is needed. The relative traces use the larger stage's
own primitive root, independent of any choice of compatible roots. -/
theorem bounded_from_host (t : a.Stage y) [Wt : WeilData t.L] (hy : 1 ≤ y)
    (hj : Wt.j = -1 / algebraMap a.F t.L (a.imaginary : a.F))
    (hi : Wt.α⁻¹.val ∈ Ô t.L) {H : ℝ} (G : Host t.L H) :
    ∃ C : ℝ, ∀ᶠ x : ℕ in atTop, ∀ s : a.Stage x,
      letI : WeilData s.L := s.weil.some.data
      BoundedScale s.L (C * (q a.Q x : ℝ) ^ 2) := by
  refine ⟨2 * Fintype.card (InfinitePlace a.F) *
    (2 * (discr a.F).natAbs + 2) + H,?_⟩
  filter_upwards [eventually_ge_atTop y,marks_count] with x hx hc s
  let : WeilData s.L := s.weil.some.data
  have hq := q_pos a.Q_pos x
  have : NeZero (q a.Q x) := ⟨hq.ne'⟩
  have hd := Int.natAbs_pos.mpr (discr_ne_zero a.F)
  obtain ⟨e⟩ := host_embedding (K := a.F) (F := t.L) hq s.prim (conductor_dvd hy hx a.Q)
  let _ := e.toAlgebra
  have : IsScalarTower a.F t.L s.L := IsScalarTower.of_algebraMap_eq' e.comp_algebraMap.symm
  have ht := host_induced t.induced s.induced
  have he := host_separates ht (adjoin_primitive_root_eq_top (A := a.F) s.prim)
  have hj' : (WeilData.j : s.L) = algebraMap t.L s.L (WeilData.j : t.L) := by
    have hs : (WeilData.j : s.L) = -1 / algebraMap a.F s.L (a.imaginary : a.F) :=
      s.weil.some.j_eq
    rw [hs,hj,map_div₀,map_neg,map_one,← IsScalarTower.algebraMap_apply a.F t.L s.L]
  have hf : Fintype.card (InfinitePlace s.L) ≤
      Fintype.card (InfinitePlace a.F) * q a.Q x := by
    simpa only [q,← hc,mul_assoc] using (s.marks hc).2.2
  let D := pullColumns ht hj' hq.ne' s.prim he s.weil.some.denominator hi
  have hb := D.scale G (mul_ne_zero hq.ne' (mul_ne_zero hd.ne' hq.ne'))
  apply hb.mono
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul (q a.Q x) (q a.Q x)]
  exact pull_cost hf hq hd H

end Colmez.ChosenBottom.Stage
